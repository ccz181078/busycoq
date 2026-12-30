From BusyCoq Require Import BigUint FibBig.
From Coq Require Import ZArith Uint63 ZifyUint63 Lia Bool List Ring.
Import ListNotations.

(** ** Products of very long numbers by transforms *)
(* A word of 54 bits is two digits of 27 bits. A number is a tree of 4^k leaves of four digits, and a product is taken
    modulo
   z^(4*4^k) - 1 and three primes below 2^29. Residues are kept below 8 p without comparisons (Montgomery, R = 2^32). *)
Local Open Scope uint63_scope.
Inductive q4 (A:Type) := N (a b c e : A).
Arguments N {A}.
Fixpoint T k : Type := match k with O => q4 int | S k => q4 (T k) end.
(* square root w and fourth root v of the constant at a node, and x = v w *)
Inductive tw := E | Q (w v x : int) (A B C D : tw).
Section Code.
Variables p q r i : int.
Definition mo s := let s := s in (s + ((s*q) land 4294967295)*p) >> 32.
Definition b1 {A} w v x a b c e (K:int->int->int->int->A) :=
  let a := mo (a*r) in let b := mo (b*v) in let c := mo (c*w) in let e := mo (e*x) in let s := a + c in let d := a+p+p
      - c in
  let t := b+e in let u := mo ((b+p+p-e)*i) in K (s+t) (s+p+p+p+p-t) (d+u) (d+p+p-u).
Definition d1 {A} w v x a b c e (K:int->int->int->int->A) :=
  let s := a+b in let d := a+p+p-b in let t := c+e in let u := mo ((c+p+p-e)*i) in
  K (mo ((s+t)*r)) (mo ((d+u)*v)) (mo ((s+p+p+p+p-t)*w)) (mo ((d+p+p-u)*x)).
Definition four (h : forall A, int->int->int->int->(int->int->int->int->A)->A) (a b c e : q4 int) : q4 (q4 int) :=
  match a, b, c, e with N a0 a1 a2 a3, N b0 b1 b2 b3, N c0 c1 c2 c3, N e0 e1 e2 e3 =>
    h _ a0 b0 c0 e0 (fun x0 y0 z0 t0 => h _ a1 b1 c1 e1 (fun x1 y1 z1 t1 => h _ a2 b2 c2 e2 (fun x2 y2 z2 t2 =>
    h _ a3 b3 c3 e3 (fun x3 y3 z3 t3 => N (N x0 x1 x2 x3) (N y0 y1 y2 y3) (N z0 z1 z2 z3) (N t0 t1 t2 t3))))) end.
Definition bf0 := Eval cbv beta delta [mo b1 four] in fun w v x => four (fun A => @b1 A w v x).
Definition ib0 := Eval cbv beta delta [mo d1 four] in fun w v x => four (fun A => @d1 A w v x).
Definition up (g : forall k, T k -> T k -> T k -> T k -> q4 (T k)) k (a b c e : q4 (T k)) : q4 (q4 (T k)) :=
  match a, b, c, e with N a0 a1 a2 a3, N b0 b1 b2 b3, N c0 c1 c2 c3, N e0 e1 e2 e3 =>
    let (x0,y0,z0,t0) := g k a0 b0 c0 e0 in let (x1,y1,z1,t1) := g k a1 b1 c1 e1 in
    let (x2,y2,z2,t2) := g k a2 b2 c2 e2 in let (x3,y3,z3,t3) := g k a3 b3 c3 e3 in
    N (N x0 x1 x2 x3) (N y0 y1 y2 y3) (N z0 z1 z2 z3) (N t0 t1 t2 t3) end.
Definition both (g0 : q4 int -> q4 int -> q4 int -> q4 int -> q4 (q4 int)) :=
  fix g k : T k -> T k -> T k -> T k -> q4 (T k) := match k with O => g0 | S k => up g k end.
Definition bf w v x := both (bf0 w v x).
Definition ib w v x := both (ib0 w v x).
Fixpoint fw k W : T k -> T k := match k with O => fun t => t | S k => fun t => match W, t with
  | Q w v x A B C D, N a b c e => let (a,b,c,e) := bf w v x k a b c e in N (fw k A a) (fw k B b) (fw k C c) (fw k D e)
  | E, _ => t end end.
Fixpoint iv k W : T k -> T k := match k with O => fun t => t | S k => fun t => match W, t with
  | Q w v x A B C D, N a b c e => ib w v x k (iv k A a) (iv k B b) (iv k C c) (iv k D e) | E, _ => t end end.
(* four digits modulo z^4 - c *)
Definition ml c (a b : q4 int) : q4 int := match a, b with N a0 a1 a2 a3, N b0 b1 b2 b3 =>
  let a0 := mo (a0*r) in let a1 := mo (a1*r) in let a2 := mo (a2*r) in let a3 := mo (a3*r) in
  let b0 := mo (b0*r) in let b1 := mo (b1*r) in let b2 := mo (b2*r) in let b3 := mo (b3*r) in
  let c1 := mo (a1*c) in let c2 := mo (a2*c) in let c3 := mo (a3*c) in
  let r0 := mo (a0*b0 + c1*b3 + c2*b2 + c3*b1) in let r1 := mo (a0*b1 + a1*b0 + c2*b3 + c3*b2) in
  let r2 := mo (a0*b2 + a1*b1 + a2*b0 + c3*b3) in let r3 := mo (a0*b3 + a1*b2 + a2*b1 + a3*b0) in
  N (mo (r0*r)) (mo (r1*r)) (mo (r2*r)) (mo (r3*r)) end.
Definition pt0 := Eval cbv beta delta [mo ml] in ml.
Fixpoint pt k W c : T k -> T k -> T k := match k with O => pt0 c | S k => fun s t => match W, s, t with
  | Q w v x A B C D, N a b c e, N a' b' c' e' => let u := mo (v*i) in
    N (pt k A v a a') (pt k B (p+p-v) b b') (pt k C u c c') (pt k D (p+p-u) e e') | E, _, _ => s end end.
Definition co x := if p <=? x then x - p else x.
Fixpoint mt g W := match W, g with Q w v _ A B C D, y::z::g => let w := co (mo (w*y)) in let v := co (mo (v*z)) in
  Q w v (co (mo (w*v))) (mt g A) (mt g B) (mt g C) (mt g D) | _, _ => E end.
Fixpoint zm g h := match g, h with a::g, b::h => co (mo (a*b)) :: zm g h | _, _ => [] end.
Fixpoint mk g k := match k with O => E | S k => let W := mk g k in let h := tl g in
  Q r r r W (mt g W) (mt h W) (mt (zm g h) W) end.
(* W holds the roots, V their inverses *)
Fixpoint chk k W V c := match k with O => true | S k => match W, V with
  | Q w v x A B C D, Q w' v' x' A' B' C' D' => let u := mo (v*i) in
    forallb (fun a => a <=? p) [w;v;x;w';v';x'] && forallb (fun a => co (mo (fst (fst a) * snd (fst a))) =? co (snd a))
      [((v,v),w); ((v,w),x); ((w,w),c); ((v',v'),w'); ((v',w'),x'); ((v,v'),r)] &&
    (chk k A A' v && chk k B B' (p+p-v) && chk k C C' u && chk k D D' (p+p-u)) | _, _ => false end end.
Fixpoint sc h k : T k -> T k := match k with
  | O => fun t => let (a,b,c,e) := t in N (mo (a*h)) (mo (b*h)) (mo (c*h)) (mo (e*h))
  | S k => fun t => let (a,b,c,e) := t in N (sc h k a) (sc h k b) (sc h k c) (sc h k e) end.
(* 1 / (4^k R^2) *)
Fixpoint sn f s k := match k with O => s | S k => co (mo (sn f s k * f)) end.
Fixpoint ta k : T k -> T k -> T k := match k with
  | O => fun a b => let (a0,a1,a2,a3) := a in let (b0,b1,b2,b3) := b in N (a0+b0) (a1+b1) (a2+b2) (a3+b3)
  | S k => fun a b => let (a0,a1,a2,a3) := a in let (b0,b1,b2,b3) := b in N (ta k a0 b0) (ta k a1 b1) (ta k a2 b2) (ta
      k a3 b3) end.
Fixpoint ts k : T k -> T k -> T k := match k with
  | O => fun a b => let (a0,a1,a2,a3) := a in let (b0,b1,b2,b3) := b in N (a0+p+p-b0) (a1+p+p-b1) (a2+p+p-b2)
      (a3+p+p-b3)
  | S k => fun a b => let (a0,a1,a2,a3) := a in let (b0,b1,b2,b3) := b in N (ts k a0 b0) (ts k a1 b1) (ts k a2 b2) (ts
      k a3 b3) end.
End Code.
Section Code2.
Variables p q r i : int.
(* the product of one or two blocks *)
Definition cv k W V c a b := iv p q r (p-i) k V (pt p q r i k W c (fw p q r i k W a) (fw p q r i k W b)).
Definition cy g h f s k (a b : list (T k)) : option (list (T k)) :=
  let W := mk p q r g k in let V := mk p q r h k in let s := sn p q f s k in if negb (chk p q r i k W V r) then None
      else
  match a, b with
  | [a], [b] => Some [sc p q s k (cv k W V r a b)]
  | [a0;a1], [b0;b1] => let W' := mt p q g W in let V' := mt p q h V in if negb (chk p q r i k W' V' (p-r)) then None
      else
    let x := cv k W V r (ta k a0 a1) (ta k b0 b1) in let y := cv k W' V' (p-r) (ts p k a0 a1) (ts p k b0 b1) in
    let s := co p (mo p q (s*(f+f))) in Some [sc p q s k (ta k x y); sc p q s k (ts p k x y)]
  | _, _ => None end.
End Code2.

(** ** The transforms act on sequences *)
Local Open Scope Z_scope.
Fixpoint sz k := match k with O => 4 | S k => 4 * sz k end.
Lemma sz_pos k : 0 < sz k. Proof. induction k; cbn [sz]; lia. Qed.
Section Ring.
Variables (K:Type) (o l:K) (ad ml_ sb:K->K->K) (op:K->K).
Hypothesis Kr : ring_theory o l ad ml_ sb op eq.
Add Ring Kr : Kr.
Notation "x + y" := (ad x y) : K_scope. Notation "x * y" := (ml_ x y) : K_scope. Notation "x - y" := (sb x y) : K_scope.
Notation "- x" := (op x) : K_scope.
Variable ph : Z -> K.
Hypothesis ph_add : forall x y, ph (x+y) = ad (ph x) (ph y).
Hypothesis ph_mul : forall x y, ph (x*y) = ml_ (ph x) (ph y).
Hypothesis ph_1 : ph 1 = l.
Lemma ph_0 : ph 0 = o.
Proof. assert (ph 0 = sb (ph (0+0)) (ph 0)) as -> by (rewrite ph_add; ring). change (0+0) with 0. ring. Qed.
Lemma ph_sub x y : ph (x-y) = sb (ph x) (ph y).
Proof. replace (ph x) with (ph ((x-y)+y)) by (f_equal; ring). rewrite ph_add. ring. Qed.
Definition ps x := ph (to_Z x).
Delimit Scope K_scope with K.
(* t as a polynomial in the shift, applied to f and read at n *)
Fixpoint ev k : T k -> (Z->K) -> Z -> K := match k with
  | O => fun t f n => let (a,b,c,e) := t in (ps a * f n + ps b * f (n+1)%Z + ps c * f (n+2)%Z + ps e * f (n+3)%Z)%K
  | S k => fun t f n => let (a,b,c,e) := t in let m := sz k in
    (ev k a f n + ev k b f (n+m)%Z + ev k c f (n+2*m)%Z + ev k e f (n+3*m)%Z)%K end.
Lemma ev_ext k : forall t f g n, (forall j, n <= j < n + sz k -> f j = g j) -> ev k t f n = ev k t g n.
Proof.
  induction k as [|k IH]; intros [a b c e] f g n H; cbn [ev sz] in *.
  - now rewrite !H by lia.
  - pose proof (sz_pos k). f_equal; [f_equal; [f_equal|]|]; apply IH; intros; apply H; lia.
Qed.
Lemma ev_lin k : forall t f g u v n, ev k t (fun j => u * f j + v * g j)%K n = (u * ev k t f n + v * ev k t g n)%K.
Proof. induction k as [|k IH]; intros [a b c e] f g u v n; cbn [ev]; [ring|]. rewrite !IH. ring. Qed.
Lemma ev_sh k : forall t f m n, ev k t (fun j => f (j+m)%Z) n = ev k t f (n+m)%Z.
Proof.
  induction k as [|k IH]; intros [a b c e] f m n; cbn [ev].
  - now replace (n+1+m) with (n+m+1) by ring; replace (n+2+m) with (n+m+2) by ring; replace (n+3+m) with (n+m+3) by
      ring.
  - rewrite !IH. now replace (n+sz k+m) with (n+m+sz k) by ring; replace (n+2*sz k+m) with (n+m+2*sz k) by ring;
      replace (n+3*sz k+m) with (n+m+3*sz k) by ring.
Qed.
Lemma ev_mul k t f u n : ev k t (fun j => u * f j)%K n = (u * ev k t f n)%K.
Proof. transitivity (ev k t (fun j => u * f j + o * f j)%K n); [apply ev_ext; intros; ring|]. rewrite ev_lin. ring. Qed.
Fixpoint bd P k : T k -> Prop := match k with
  | O => fun t => let (a,b,c,e) := t in to_Z a < P /\ to_Z b < P /\ to_Z c < P /\ to_Z e < P
  | S k => fun t => let (a,b,c,e) := t in bd P k a /\ bd P k b /\ bd P k c /\ bd P k e end.
Lemma bd_le P P' k : P <= P' -> forall t, bd P k t -> bd P' k t.
Proof. intro. induction k as [|k IH]; intros [a b c e]; cbn; [lia|]. intuition. Qed.

Fixpoint evl k (t:list (T k)) f n := match t with [] => o | a::t => (ev k a f n + evl k t f (n + sz k)%Z)%K end.
Lemma evl_ext k t : forall f g n, (forall j, n <= j < n + Z.of_nat (length t) * sz k -> f j = g j) -> evl k t f n =
    evl k t g n.
Proof.
  pose proof (sz_pos k). induction t as [|a t IH]; intros f g n H1; cbn [evl length] in *; [reflexivity|]. f_equal.
  - apply ev_ext. intros. apply H1. lia.
  - apply IH. intros. apply H1. lia.
Qed.
Lemma evl_sh k t : forall f m n, evl k t (fun j => f (j+m)%Z) n = evl k t f (n+m).
Proof.
  induction t as [|a t IH]; intros f m n; cbn [evl]; [reflexivity|]. rewrite ev_sh, IH. now replace (n+sz k+m) with
      (n+m+sz k) by ring.
Qed.
Variables p q r i : int.
Notation P := (to_Z p).
Hypothesis Hp : 0 < P <= 2^29.
Hypothesis Hq : (P * to_Z q + 1) mod 2^32 = 0.
Hypothesis Hr : to_Z r <= P.
Hypothesis Hi : to_Z i <= P.
Variable rho : K.
Hypothesis KP : ph P = o.
Hypothesis KR : (ph (2^32) * rho)%K = l.
Hypothesis Kpr : ps r = ph (2^32).
Hypothesis Kpi : (ps i * rho * (ps i * rho))%K = (- l)%K.
Notation mo := (mo p q).
Lemma mo_z s : to_Z s <= 2^62 -> exists m, to_Z (mo s) * 2^32 = to_Z s + m * P /\ 0 <= m < 2^32.
Proof.
  intro H. unfold BigNtt.mo. cbv zeta. set (m := to_Z (s*q land 4294967295)%uint63).
  assert (M : m = (to_Z s * to_Z q) mod 2^32).
  { unfold m. rewrite land_spec'. change (to_Z 4294967295) with (Z.ones 32). rewrite Z.land_ones, mul_spec by lia.
    change wB with (2^32*2^31). rewrite Z.rem_mul_r by lia. rewrite (Z.mul_comm (2^32)), Z_mod_plus_full. now rewrite
        Z.mod_mod by lia. }
  assert (0 <= m < 2^32) by (rewrite M; apply Z.mod_pos_bound; lia). exists m. split; [|assumption].
  pose proof (to_Z_bounded s). assert (0 <= m*P <= 2^32*2^29) by nia.
  rewrite lsr_Z, add_spec, mul_spec. fold m. change (to_Z 32) with 32. change wB with (2^63) in *.
  rewrite (Z.mod_small (m*P)), Z.mod_small by lia.
  assert ((to_Z s + m*P) mod 2^32 = 0) as D.
  { rewrite M, Z.add_mod, Z.mul_mod_idemp_l, <-Z.add_mod by lia.
    replace (to_Z s + to_Z s * to_Z q * P) with (to_Z s * (P * to_Z q + 1)) by ring. now rewrite Z.mul_mod, Hq,
        Z.mul_0_r by lia. }
  pose proof (Z.div_mod (to_Z s + m*P) (2^32) ltac:(lia)). lia.
Qed.
Lemma mo_k s : to_Z s <= 2^62 -> ps (mo s) = (ps s * rho)%K.
Proof.
  intro H. destruct (mo_z s H) as (m & E & _). apply (f_equal ph) in E. rewrite ph_add, !ph_mul, KP in E.
  unfold ps. transitivity (ph (to_Z (mo s)) * (ph (2^32) * rho))%K; [rewrite KR; ring|]. 
  transitivity (ph (to_Z (mo s)) * ph (2^32) * rho)%K; [ring|]. rewrite E. ring.
Qed.
Lemma mo_1 x w : to_Z x <= 8*P -> to_Z w <= P -> to_Z (mo (x*w)) < 2*P /\ ps (mo (x*w)) = (ps x * (ps w * rho))%K.
Proof.
  intros X W. pose proof (to_Z_bounded x). pose proof (to_Z_bounded w).
  assert (M : to_Z (x*w)%uint63 = to_Z x * to_Z w) by (rewrite mul_spec; apply Z.mod_small; change wB with (2^63); nia).
  assert (to_Z x * to_Z w <= 2^32 * P) by nia. destruct (mo_z (x*w)) as (m & E & L); [lia|]. split; [nia|].
  rewrite mo_k by lia. unfold ps. rewrite M, ph_mul. ring.
Qed.
Definition om w := (ps w * rho)%K.
Lemma om_r : om r = l. Proof. unfold om. now rewrite Kpr. Qed.
Ltac uz := repeat match goal with |- context[to_Z ?x] => let y := fresh "y" in
    match x with (?a + ?b)%uint63 => rewrite (add_spec a b) | (?a - ?b)%uint63 => rewrite (sub_spec a b) end end;
  change wB with (2^63); rewrite ?Z.mod_small by lia.
Ltac kp := rewrite ?ph_add, ?ph_sub, ?ph_add, ?KP; fold ps.
Lemma add_k a b : to_Z a + to_Z b < 2^63 -> to_Z (a+b)%uint63 = to_Z a + to_Z b /\ ps (a+b)%uint63 = (ps a + ps b)%K.
Proof.
  intro. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). unfold ps. rewrite <-ph_add, add_spec.
  rewrite Z.mod_small by (change wB with (2^63); lia). now split.
Qed.
Lemma sub_k a b : to_Z b <= to_Z a -> to_Z (a-b)%uint63 = to_Z a - to_Z b /\ ps (a-b)%uint63 = (ps a - ps b)%K.
Proof.
  intro. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). unfold ps. rewrite <-ph_sub, sub_spec.
  rewrite Z.mod_small by (change wB with (2^63) in *; lia). now split.
Qed.
Lemma ps_p : ps p = o. Proof. exact KP. Qed.
(* names every sum and difference in the goal, with its size and its value *)
Ltac st1 a b L := let y := fresh "y" in let H := fresh "H" in let E := fresh "E" in
  destruct (L a b ltac:(lia)) as [H E]; pose proof (to_Z_bounded (match L with _ => a end)); pose proof (to_Z_bounded
      b);
  rewrite ?ps_p in E.
Ltac st := repeat match goal with
  | |- context[(?a + ?b)%uint63] => is_var a; is_var b; let H := fresh "H" in let E := fresh "E" in let y := fresh "y"
      in
      destruct (add_k a b ltac:(lia)) as [H E]; set (y := (a+b)%uint63) in *; clearbody y
  | |- context[(?a - ?b)%uint63] => is_var a; is_var b; let H := fresh "H" in let E := fresh "E" in let y := fresh "y"
      in
      destruct (sub_k a b ltac:(lia)) as [H E]; set (y := (a-b)%uint63) in *; clearbody y
  | |- context[mo (?a * ?b)%uint63] => is_var a; is_var b; let H := fresh "H" in let E := fresh "E" in let y := fresh
      "y" in
      destruct (mo_1 a b ltac:(lia) ltac:(lia)) as [H E]; set (y := mo (a*b)%uint63) in *; clearbody y; pose proof
          (to_Z_bounded y) end.
Notation I := (om i).
Lemma I2 x : (I * (I * x))%K = (- x)%K. Proof. transitivity ((I * I) * x)%K; [ring|]. unfold om. rewrite Kpi. ring. Qed.
Definition app (m:K*K*K*K) a b c e := let '(u,v,w,x) := m in (u*a + v*b + w*c + x*e)%K.
(* a map on four digits that is linear with rows M1 .. M4 *)
Definition tr (h : forall A, int->int->int->int->(int->int->int->int->A)->A) B B' M1 M2 M3 M4 := forall a b c e,
  to_Z a < B -> to_Z b < B -> to_Z c < B -> to_Z e < B -> exists x y z t,
  (forall A F, h A a b c e F = F x y z t) /\
  (to_Z x < B' /\ ps x = app M1 (ps a) (ps b) (ps c) (ps e)) /\ (to_Z y < B' /\ ps y = app M2 (ps a) (ps b) (ps c) (ps
      e)) /\
  (to_Z z < B' /\ ps z = app M3 (ps a) (ps b) (ps c) (ps e)) /\ (to_Z t < B' /\ ps t = app M4 (ps a) (ps b) (ps c) (ps
      e)).
Definition is k M (a b c e z : T k) := forall f n, ev k z f n = app M (ev k a f n) (ev k b f n) (ev k c f n) (ev k e f
    n).
Lemma both_ok h B B' M1 M2 M3 M4 : tr h B B' M1 M2 M3 M4 -> forall k a b c e, bd B k a -> bd B k b -> bd B k c -> bd B
    k e ->
  let (x,y,z,t) := both (four h) k a b c e in (bd B' k x /\ is k M1 a b c e x) /\ (bd B' k y /\ is k M2 a b c e y) /\
    (bd B' k z /\ is k M3 a b c e z) /\ (bd B' k t /\ is k M4 a b c e t).
Proof.
  intro H. destruct M1 as [ [ [m1 m2] m3] m4], M2 as [ [ [m5 m6] m7] m8], M3 as [ [ [m9 m10] m11] m12], M4 as [ [ [m13
      m14] m15] m16].
  induction k as [|k IH]; cbn [T]; intros [a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] [e0 e1 e2 e3]; cbn [bd];
    intros (A0&A1&A2&A3) (B0&B1&B2&B3)
    (C0&C1&C2&C3) (E0&E1&E2&E3).
  - destruct (H a0 b0 c0 e0) as (x0&y0&z0&t0&F0&(X0&X0')&(Y0&Y0')&(Z0&Z0')&T0&T0'); [assumption..|].
    destruct (H a1 b1 c1 e1) as (x1&y1&z1&t1&F1&(X1&X1')&(Y1&Y1')&(Z1&Z1')&T1&T1'); [assumption..|].
    destruct (H a2 b2 c2 e2) as (x2&y2&z2&t2&F2&(X2&X2')&(Y2&Y2')&(Z2&Z2')&T2&T2'); [assumption..|].
    destruct (H a3 b3 c3 e3) as (x3&y3&z3&t3&F3&(X3&X3')&(Y3&Y3')&(Z3&Z3')&T3&T3'); [assumption..|].
    cbn [both four]. rewrite F0, F1, F2, F3. unfold is. cbn [bd ev]. unfold app in *. 
    repeat split; try assumption; intros f n; rewrite ?X0', ?X1', ?X2', ?X3', ?Y0', ?Y1', ?Y2', ?Y3', ?Z0', ?Z1',
        ?Z2', ?Z3',
      ?T0', ?T1', ?T2', ?T3'; ring.
  - cbn [both up]. fold (both (four h)).
    pose proof (IH a0 b0 c0 e0) as F0. destruct (both _ k a0 b0 c0 e0) as [x0 y0 z0 t0].
    pose proof (IH a1 b1 c1 e1) as F1. destruct (both _ k a1 b1 c1 e1) as [x1 y1 z1 t1].
    pose proof (IH a2 b2 c2 e2) as F2. destruct (both _ k a2 b2 c2 e2) as [x2 y2 z2 t2].
    pose proof (IH a3 b3 c3 e3) as F3. destruct (both _ k a3 b3 c3 e3) as [x3 y3 z3 t3].
    destruct F0 as ((X0&X0')&(Y0&Y0')&(Z0&Z0')&T0&T0'); [assumption..|].
    destruct F1 as ((X1&X1')&(Y1&Y1')&(Z1&Z1')&T1&T1'); [assumption..|].
    destruct F2 as ((X2&X2')&(Y2&Y2')&(Z2&Z2')&T2&T2'); [assumption..|].
    destruct F3 as ((X3&X3')&(Y3&Y3')&(Z3&Z3')&T3&T3'); [assumption..|].
    unfold is, app in *. cbn [bd ev]. repeat split; try assumption; intros f n; rewrite ?X0', ?X1', ?X2', ?X3', ?Y0',
        ?Y1',
      ?Y2', ?Y3', ?Z0', ?Z1', ?Z2', ?Z3', ?T0', ?T1', ?T2', ?T3'; ring.
Qed.
Section Node.
Variables w v x : int.
Hypothesis Hw : to_Z w <= P.
Hypothesis Hv : to_Z v <= P.
Hypothesis Hx : to_Z x <= P.
Lemma b1_ok : tr (fun A => @b1 p q r i A w v x) (8*P) (8*P)
  (l, om v, om w, om x)%K
  (l, - om v, om w, - om x)%K
  (l, I * om v, - om w, - (I * om x))%K
  (l, - (I * om v), - om w, I * om x)%K.
Proof.
  intros a b c e ? ? ? ?. pose proof ps_p as PP. do 4 eexists. unfold app. split; [intros; unfold b1; cbv zeta;
      reflexivity|].
  pose proof (to_Z_bounded a); pose proof (to_Z_bounded b); pose proof (to_Z_bounded c); pose proof (to_Z_bounded e).
  st. change (ps r * rho)%K with (om r) in *. rewrite om_r in *. unfold om.
  repeat split; try lia; repeat match goal with E : ps ?y = _ |- context[ps ?y] => rewrite E end; rewrite ?PP; ring.
Qed.
Lemma bf_ok k a b c e : bd (8*P) k a -> bd (8*P) k b -> bd (8*P) k c -> bd (8*P) k e ->
  let (x0,y0,z0,t0) := bf p q r i w v x k a b c e in
  (bd (8*P) k x0 /\ is k (l, om v, om w, om x)%K a b c e x0) /\ (bd (8*P) k y0 /\ is k (l, - om v, om w, - om x)%K a b
      c e y0) /\
  (bd (8*P) k z0 /\ is k (l, I * om v, - om w, - (I * om x))%K a b c e z0) /\
  (bd (8*P) k t0 /\ is k (l, - (I * om v), - om w, I * om x)%K a b c e t0).
Proof. exact (both_ok _ _ _ _ _ _ _ b1_ok k a b c e). Qed.
End Node.
Section Back.
Variables w v x j : int.
Hypothesis Hw : to_Z w <= P.
Hypothesis Hv : to_Z v <= P.
Hypothesis Hx : to_Z x <= P.
Hypothesis Hj : to_Z j <= P.
Lemma d1_ok : tr (fun A => @d1 p q r j A w v x) (2*P) (2*P)
  (l, l, l, l)%K
  (om v, - om v, om v * om j, - (om v * om j))%K
  (om w, om w, - om w, - om w)%K
  (om x, - om x, - (om x * om j), om x * om j)%K.
Proof.
  intros a b c e ? ? ? ?. pose proof ps_p as PP. do 4 eexists. unfold app. split; [intros; unfold d1; cbv zeta;
      reflexivity|].
  pose proof (to_Z_bounded a); pose proof (to_Z_bounded b); pose proof (to_Z_bounded c); pose proof (to_Z_bounded e).
  st. change (ps r * rho)%K with (om r) in *. rewrite om_r in *. unfold om.
  repeat split; try lia; repeat match goal with E : ps ?y = _ |- context[ps ?y] => rewrite E end; rewrite ?PP; ring.
Qed.
Lemma ib_ok k a b c e : bd (2*P) k a -> bd (2*P) k b -> bd (2*P) k c -> bd (2*P) k e ->
  let (x0,y0,z0,t0) := ib p q r j w v x k a b c e in
  (bd (2*P) k x0 /\ is k (l, l, l, l)%K a b c e x0) /\
  (bd (2*P) k y0 /\ is k (om v, - om v, om v * om j, - (om v * om j))%K a b c e y0) /\
  (bd (2*P) k z0 /\ is k (om w, om w, - om w, - om w)%K a b c e z0) /\
  (bd (2*P) k t0 /\ is k (om x, - om x, - (om x * om j), om x * om j)%K a b c e t0).
Proof. exact (both_ok _ _ _ _ _ _ _ d1_ok k a b c e). Qed.
End Back.
Lemma mo_2 x w : to_Z x * to_Z w <= 2^32 * P -> to_Z (mo (x*w)) < 2*P /\ ps (mo (x*w)) = (ps x * (ps w * rho))%K.
Proof.
  intros X. pose proof (to_Z_bounded x). pose proof (to_Z_bounded w).
  assert (M : to_Z (x*w)%uint63 = to_Z x * to_Z w) by (rewrite mul_spec; apply Z.mod_small; change wB with (2^63); nia).
  destruct (mo_z (x*w)) as (m & E & L); [lia|]. split; [nia|]. rewrite mo_k by lia. unfold ps. rewrite M, ph_mul. ring.
Qed.
Lemma mo_4 a b c d a' b' c' d' : to_Z a < 2*P -> to_Z b < 2*P -> to_Z c < 2*P -> to_Z d < 2*P ->
  to_Z a' < 2*P -> to_Z b' < 2*P -> to_Z c' < 2*P -> to_Z d' < 2*P -> to_Z (mo (a*a' + b*b' + c*c' + d*d')) < 8*P /\
  ps (mo (a*a' + b*b' + c*c' + d*d')) = ((ps a*ps a' + ps b*ps b' + ps c*ps c' + ps d*ps d') * rho)%K.
Proof.
  intros A B C D A' B' C' D'.
  assert (M : forall x y, to_Z x < 2*P -> to_Z y < 2*P -> to_Z (x*y)%uint63 <= 2^60 /\ to_Z (x*y)%uint63 <= 4*P*P /\
    ps (x*y)%uint63 = (ps x * ps y)%K).
  { intros x y X Y. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). unfold ps. rewrite <-ph_mul, mul_spec.
    assert (0 <= to_Z x * to_Z y <= 4*P*P) by nia. assert (4*P*P <= 2^60) by nia.
    rewrite Z.mod_small by (change wB with (2^63); lia). split; [lia|now split]. }
  destruct (M a a' A A') as (Ab&A4&Ak), (M b b' B B') as (Bb&B4&Bk), (M c c' C C') as (Cb&C4&Ck), (M d d' D D') as
      (Db&D4&Dk).
  destruct (add_k (a*a') (b*b')) as [S1 K1]; [lia|]. destruct (add_k (a*a' + b*b') (c*c')) as [S2 K2]; [lia|].
  destruct (add_k (a*a' + b*b' + c*c') (d*d')) as [S3 K3]; [lia|]. set (s := (_ + d*d')%uint63) in *. clearbody s.
  destruct (mo_z s) as (m & Em & Lm); [lia|]. split; [nia|]. rewrite mo_k, K3, K2, K1, Ak, Bk, Ck, Dk by lia.
      reflexivity.
Qed.
Lemma ml_ok c a b : to_Z c <= 2*P -> bd (8*P) 0 a -> bd (8*P) 0 b -> bd (2*P) 0 (pt0 p q r c a b) /\
  forall f, (forall n, f (n+4)%Z = om c * f n)%K -> forall n, ev 0 (pt0 p q r c a b) f n = (rho * ev 0 a (fun j => ev
      0 b f j) n)%K.
Proof.
  intro Hc. destruct a as [a0 a1 a2 a3], b as [b0 b1 b2 b3]. cbn [bd]. intros (A0&A1&A2&A3) (B0&B1&B2&B3).
  change (pt0 p q r c) with (ml p q r c). unfold ml.
  assert (R : forall a, to_Z a < 8*P -> to_Z (mo (a*r)) < 2*P /\ ps (mo (a*r)) = ps a).
  { intros a A. destruct (mo_1 a r) as [L ->]; [lia..|]. split; [exact L|]. fold (om r). rewrite om_r. ring. }
  assert (R' : forall a, to_Z a < 2*P -> to_Z (mo (a*c)) < 2*P /\ ps (mo (a*c)) = (ps a * om c)%K).
  { intros a A. apply mo_2. pose proof (to_Z_bounded a). pose proof (to_Z_bounded c). nia. }
  repeat match goal with H : to_Z ?a < 8*P |- _ => let y := fresh "y" in let H1 := fresh "H" in let E := fresh "E" in
    destruct (R a H) as [H1 E]; clear H; set (y := mo (a*r)) in *; clearbody y end.
  repeat match goal with |- context[mo (?a*c)] => let y := fresh "y" in let H1 := fresh "H" in let E := fresh "E" in
    destruct (R' a ltac:(assumption)) as [H1 E]; set (y := mo (a*c)) in *; clearbody y end.
  repeat match goal with |- context[mo (?a*?a' + ?b*?b' + ?c*?c' + ?d*?d')] => let y := fresh "y" in let H1 := fresh
      "H" in
    let E := fresh "E" in destruct (mo_4 a b c d a' b' c' d') as [H1 E]; [assumption..|];
    set (y := mo (a*a' + b*b' + c*c' + d*d')) in *; clearbody y end.
  repeat match goal with H : to_Z ?a < 8*P |- _ => let y := fresh "y" in let H1 := fresh "H" in let E := fresh "E" in
    destruct (R a H) as [H1 E]; clear H; set (y := mo (a*r)) in *; clearbody y end.
  cbv zeta. cbn [bd]. split; [now repeat split|]. intros f F n. cbn [ev].
  replace (n+1+3) with (n+4) by ring. replace (n+2+2) with (n+4) by ring. replace (n+3+1) with (n+4) by ring.
  replace (n+2+3) with (n+1+4) by ring. replace (n+3+2) with (n+1+4) by ring. replace (n+3+3) with (n+2+4) by ring.
  rewrite !F. replace (n+1+1) with (n+2) by ring. replace (n+1+2) with (n+3) by ring. replace (n+2+1) with (n+3) by
      ring.
  repeat match goal with E : ps ?y = _ |- context[ps ?y] => rewrite E end. ring.
Qed.
Lemma co_k x : ps (co p x) = ps x.
Proof.
  unfold co. destruct (p <=? x)%uint63 eqn:E; [|reflexivity]. apply leb_spec in E. destruct (sub_k x p E) as [_ ->].
  rewrite ps_p. ring.
Qed.
Lemma chk_n k w v x A B C D w' v' x' A' B' C' D' c :
  chk p q r i (S k) (Q w v x A B C D) (Q w' v' x' A' B' C' D') c = true -> to_Z c <= 2*P ->
  (to_Z w <= P /\ to_Z v <= P /\ to_Z x <= P) /\ (to_Z w' <= P /\ to_Z v' <= P /\ to_Z x' <= P) /\
  (om w = om v * om v /\ om x = om v * (om v * om v) /\ om c = om v * (om v * (om v * om v)))%K /\
  (om w' = om v' * om v' /\ om x' = om v' * (om v' * om v') /\ om v * om v' = l)%K /\
  chk p q r i k A A' v = true /\ chk p q r i k B B' (p+p-v) = true /\
  chk p q r i k C C' (mo (v*i)) = true /\ chk p q r i k D D' (p+p-mo (v*i)) = true.
Proof.
  intros H Lc. cbn [chk forallb fst snd] in H. rewrite !andb_true_iff, !Uint63.leb_spec, !Uint63.eqb_spec in H.
  destruct H as (((Lw&Lv&Lx&Lw'&Lv'&Lx'&_)&(E1&E2&E3&E4&E5&E6&_))&((CA&CB)&CC)&CD).
  assert (G : forall a b d, to_Z a <= P -> to_Z b <= P -> co p (mo (a*b)) = co p d -> om d = (om a * om b)%K).
  { intros a b d La Lb Ed. apply (f_equal ps) in Ed. rewrite !co_k in Ed. unfold om. rewrite <-Ed.
    destruct (mo_1 a b) as [_ ->]; [lia..|]. ring. }
  apply G in E1, E2, E3, E4, E5, E6; [|assumption..]. rewrite E3, E2, E1, E5, E4, <-E6, om_r. repeat split; try
      assumption; ring.
Qed.
Notation cv := (cv p q r i).
Fixpoint Nc k := match k with O => rho | S k => ((l+l+l+l) * Nc k)%K end.
Lemma om_sub c : to_Z c <= 2*P -> to_Z (p+p - c)%uint63 <= 2*P /\ om (p+p - c)%uint63 = (- om c)%K.
Proof.
  intro L. pose proof (to_Z_bounded c). destruct (add_k p p) as [A A']; [lia|]. destruct (sub_k (p+p) c) as [B B'];
      [lia|].
  split; [lia|]. unfold om. rewrite B', A', ps_p. ring.
Qed.
Lemma ni : to_Z (p-i)%uint63 <= P /\ om (p-i)%uint63 = (- I)%K.
Proof. pose proof (to_Z_bounded i). destruct (sub_k p i Hi) as [A B]. split; [lia|]. unfold om. rewrite B, ps_p. ring.
    Qed.
(* a piece of the transform acts on the sequences that u multiplies *)
Lemma chl k u (a0 a1 a2 a3 z : T k) g n : (forall n, g (n + sz k)%Z = u * g n)%K ->
  is k (l, u, u*u, u*(u*u))%K a0 a1 a2 a3 z -> ev k z g n = ev (S k) (N a0 a1 a2 a3) g n.
Proof.
  intros G H. rewrite H. unfold app. cbn [ev].
  assert (S1 : forall a n, ev k a g (n + sz k) = (u * ev k a g n)%K).
  { intros a m. rewrite <-ev_sh, <-ev_mul. apply ev_ext. intros. apply G. }
  replace (n + 2*sz k) with (n + sz k + sz k) by ring. replace (n + 3*sz k) with (n + sz k + sz k + sz k) by ring.
  rewrite !S1. ring.
Qed.
Definition fj k u (f:Z->K) n := (u*(u*u) * f n + (u*u) * f (n + sz k)%Z + (u * f (n + 2*sz k)%Z + l * f (n + 3*sz
    k)%Z))%K.
Lemma fj_u k u c f n : (forall n, f (n + sz (S k))%Z = c * f n)%K -> c = (u*(u*(u*u)))%K -> fj k u f (n + sz k) = (u *
    fj k u f n)%K.
Proof.
  intros F E. unfold fj. replace (n + sz k + sz k) with (n + 2*sz k) by ring. replace (n + sz k + 2*sz k) with (n +
      3*sz k) by ring.
  replace (n + sz k + 3*sz k) with (n + sz (S k)) by (cbn [sz]; ring). rewrite F, E. ring.
Qed.
Lemma ev_fj k j (a : T j) u f n :
  ev j a (fj k u f) n = (u*(u*u) * ev j a f n + (u*u) * ev j a f (n + sz k)%Z + u * ev j a f (n + 2*sz k)%Z + ev j a f
      (n + 3*sz k)%Z)%K.
Proof.
  unfold fj. transitivity (ev j a (fun n => l * (u*(u*u) * f n + (u*u) * f (n + sz k)%Z) + l * (u * f (n + 2*sz k)%Z +
      l * f (n + 3*sz k)%Z))%K n);
    [apply ev_ext; intros; ring|]. rewrite !ev_lin, !(ev_sh j a f). ring.
Qed.
Theorem cv_ok : forall k W V c a b, chk p q r i k W V c = true -> to_Z c <= 2*P -> bd (8*P) k a -> bd (8*P) k b ->
  bd (2*P) k (cv k W V c a b) /\ forall f, (forall n, f (n + sz k)%Z = om c * f n)%K ->
  forall n, ev k (cv k W V c a b) f n = (Nc k * ev k a (fun j => ev k b f j) n)%K.
Proof.
  intro k. induction k as [|k IH]; intros W V c a b H Lc A B; [now apply (ml_ok c a b)|].
  destruct W as [|w v x W1 W2 W3 W4], V as [|w' v' x' V1 V2 V3 V4]; try discriminate H.
  destruct (chk_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Lc) as
      ((Lw&Lv&Lx)&(Lw'&Lv'&Lx')&(Ew&Ex&Ec)&(Ew'&Ex'&E1)&C1&C2&C3&C4). clear H.
  destruct a as [a0 a1 a2 a3], b as [b0 b1 b2 b3], A as (A0&A1&A2&A3), B as (B0&B1&B2&B3).
  unfold BigNtt.cv. cbn [fw]. 
  pose proof (bf_ok w v x Lw Lv Lx k a0 a1 a2 a3 A0 A1 A2 A3) as FA. destruct (bf p q r i w v x k a0 a1 a2 a3) as [x0
      x1 x2 x3].
  pose proof (bf_ok w v x Lw Lv Lx k b0 b1 b2 b3 B0 B1 B2 B3) as FB. destruct (bf p q r i w v x k b0 b1 b2 b3) as [y0
      y1 y2 y3].
  destruct FA as ((X0&X0')&(X1&X1')&(X2&X2')&X3&X3'), FB as ((Y0&Y0')&(Y1&Y1')&(Y2&Y2')&Y3&Y3').
  cbn [pt iv]. set (u := mo (v*i)) in *. destruct (mo_1 v i) as [Lu Eu]; [lia..|]. fold u I in Lu, Eu.
  assert (Eu' : om u = (I * om v)%K) by (unfold om at 1; rewrite Eu; unfold om; ring).
  destruct (om_sub v) as [Lv2 Ev2]; [lia|]. destruct (om_sub u) as [Lu2 Eu2]; [lia|].
  destruct (IH _ _ _ _ _ C1 ltac:(lia) X0 Y0) as [P0 Q0]. destruct (IH _ _ _ _ _ C2 Lv2 X1 Y1) as [P1 Q1].
  destruct (IH _ _ _ _ _ C3 ltac:(lia) X2 Y2) as [P2 Q2]. destruct (IH _ _ _ _ _ C4 Lu2 X3 Y3) as [P3 Q3]. clear IH.
  unfold BigNtt.cv in *. fold (cv k W1 V1 v x0 y0) (cv k W2 V2 (p+p-v) x1 y1) (cv k W3 V3 u x2 y2) (cv k W4 V4 (p+p-u)
      x3 y3) in *.
  generalize dependent (cv k W1 V1 v x0 y0). generalize dependent (cv k W2 V2 (p+p-v) x1 y1).
  generalize dependent (cv k W3 V3 u x2 y2). generalize dependent (cv k W4 V4 (p+p-u) x3 y3).
  intros z3 P3 Q3 z2 P2 Q2 z1 P1 Q1 z0 P0 Q0. destruct ni as [Ln En].
  pose proof (ib_ok w' v' x' (p-i)%uint63 Lw' Lv' Lx' Ln k z0 z1 z2 z3 P0 P1 P2 P3) as F.
  destruct (ib p q r (p-i) w' v' x' k z0 z1 z2 z3) as [t0 t1 t2 t3]. destruct F as ((B0'&M0)&(B1'&M1)&(B2'&M2)&B3'&M3).
  split; [now repeat split|]. intros f F n. rewrite En in *.
  set (a := N a0 a1 a2 a3 : T (S k)). set (b := N b0 b1 b2 b3 : T (S k)).
  assert (G : forall u z xx yy, (forall f, (forall n, f (n + sz k)%Z = u * f n)%K ->
      forall n, ev k z f n = (Nc k * ev k xx (fun j => ev k yy f j) n)%K) ->
    is k (l, u, u*u, u*(u*u))%K a0 a1 a2 a3 xx -> is k (l, u, u*u, u*(u*u))%K b0 b1 b2 b3 yy -> om c = (u*(u*(u*u)))%K
        ->
    ev k z (fj k u f) n = (Nc k * ev (S k) a (fun j => ev (S k) b (fj k u f) j) n)%K).
  { intros u0 z xx yy Hz Ha Hb Hc. pose proof (fun n => fj_u k u0 _ f n F Hc) as U. rewrite (Hz _ U). f_equal.
    transitivity (ev k xx (fun j => ev (S k) b (fj k u0 f) j) n); [apply ev_ext; intros; now apply (chl k u0)|].
    apply (chl k u0); [|assumption]. intro m. rewrite <-ev_sh, <-ev_mul. apply ev_ext. intros. apply U. }
  assert (R : forall u n, ev (S k) a (fun j => ev (S k) b (fj k u f) j) n = (u*(u*u) * ev (S k) a (fun j => ev (S k) b
      f j) n +
    (u*u) * ev (S k) a (fun j => ev (S k) b f (j + sz k)%Z) n + u * ev (S k) a (fun j => ev (S k) b f (j + 2*sz k)%Z)
        n +
    ev (S k) a (fun j => ev (S k) b f (j + 3*sz k)%Z) n)%K).
  { intros u0 m. pose proof (ev_fj k (S k) a u0 (fun j => ev (S k) b f j) m) as Y.
    rewrite <-!(ev_sh (S k) a (fun j => ev (S k) b f j)) in Y. rewrite <-Y. apply ev_ext. intros. rewrite ev_fj.
        unfold fj. ring. }
  assert (D : (I*I = -l)%K) by exact Kpi.
  set (J := I) in *. clearbody J.
  assert (rw : forall m m' z a0 a1 a2 a3, is k m a0 a1 a2 a3 z -> m = m' -> is k m' a0 a1 a2 a3 z) by (now intros;
      subst).
  assert (H0 := G (om v) z0 x0 y0 Q0). assert (H1 := G (- om v)%K z1 x1 y1 ltac:(intros; apply Q1; now rewrite Ev2)).
  assert (H2 := G (J * om v)%K z2 x2 y2 ltac:(intros; apply Q2; now rewrite Eu')).
  assert (H3 := G (- (J * om v))%K z3 x3 y3 ltac:(intros; apply Q3; now rewrite Eu2, Eu')).
  rewrite Ew, Ex in *. repeat match goal with
    | H : ?A -> _ |- _ => match A with is _ _ _ _ _ _ _ => idtac | om c = _ => idtac end; assert A as HA; [first
        [eapply rw;
        [eassumption|]; repeat match goal with |- (_,_) = (_,_) => apply f_equal2 end; ring [D]|rewrite Ec; ring [D]
            ]|specialize (H HA); clear HA] end.
  clear G rw X0' X1' X2' X3' Y0' Y1' Y2' Y3' Q0 Q1 Q2 Q3. rewrite ev_fj, R in H0, H1, H2, H3. clear R.
  cbn [Nc]. set (h0 := ev (S k) a _ n) in *. set (h1 := ev (S k) a (fun j => ev (S k) b f (j + sz k)) n) in *.
  set (h2 := ev (S k) a (fun j => ev (S k) b f (j + 2 * sz k)) n) in *.
  set (h3 := ev (S k) a (fun j => ev (S k) b f (j + 3 * sz k)) n) in *. clearbody h0 h1 h2 h3. cbn [ev]. rewrite M0,
      M1, M2, M3, Ew', Ex'. unfold app.
  set (V := om v) in *. set (V' := om v') in *. clearbody V V'.
  repeat match goal with |- context[ev k ?z f ?m] => let y := fresh "y" in set (y := ev k z f m) in *; clearbody y end.
  match type of H0 with ?a0 = ?b0 => match type of H1 with ?a1 = ?b1 => match type of H2 with ?a2 = ?b2 =>
    match type of H3 with ?a3 = ?b3 => set (Y := (V'*(V'*V'))%K);
      transitivity (Y*a0 + - Y*a1 + (J*Y)*a2 + - (J*Y)*a3)%K; [|rewrite H0, H1, H2, H3]; unfold Y; ring [E1 D] end end
          end end.
Qed.
Lemma co_le x : to_Z x <= 2*P -> to_Z (co p x) <= P.
Proof.
  intro. unfold co. destruct (p <=? x)%uint63 eqn:E; [apply leb_spec in E; destruct (sub_k x p E) as [-> _]; lia|].
  destruct (Z_le_gt_dec (to_Z x) P); [assumption|]. exfalso. apply not_true_iff_false in E. apply E, leb_spec. lia.
Qed.
Lemma sc_ok h k : to_Z h <= P -> forall t, bd (8*P) k t -> bd (2*P) k (sc p q h k t) /\ forall f n, ev k (sc p q h k
    t) f n = (om h * ev k t f n)%K.
Proof.
  intro Hh. induction k as [|k IH]; intros [a b c e] (A&B&C&D); cbn [sc bd ev].
  - destruct (mo_1 a h ltac:(lia) Hh) as [? ->], (mo_1 b h ltac:(lia) Hh) as [? ->], (mo_1 c h ltac:(lia) Hh) as [? ->],
      (mo_1 e h ltac:(lia) Hh) as [? ->].
    split; [repeat split; assumption|]. intros. unfold om. ring.
  - destruct (IH a A), (IH b B), (IH c C), (IH e D). split; [now repeat split|]. intros f n.
    repeat match goal with H : forall f n, ev _ _ _ _ = _ |- _ => rewrite H; clear H end. ring.
Qed.
Lemma ta_ok B k : B <= 2^40 -> forall a b, bd B k a -> bd B k b -> bd (2*B) k (ta k a b) /\ forall f n, ev k (ta k a
    b) f n = (ev k a f n + ev k b f n)%K.
Proof.
  intro HB. induction k as [|k IH]; intros [a0 a1 a2 a3] [b0 b1 b2 b3] (A0&A1&A2&A3) (B0&B1&B2&B3); cbn [ta bd ev].
  - destruct (add_k a0 b0 ltac:(lia)) as [? ->], (add_k a1 b1 ltac:(lia)) as [? ->], (add_k a2 b2 ltac:(lia)) as [? ->],
      (add_k a3 b3 ltac:(lia)) as [? ->].
    split; [lia|]. intros. ring.
  - destruct (IH _ _ A0 B0), (IH _ _ A1 B1), (IH _ _ A2 B2), (IH _ _ A3 B3). split; [now repeat split|]. intros f n.
    repeat match goal with H : forall f n, ev _ _ _ _ = _ |- _ => rewrite H; clear H end. ring.
Qed.
Lemma ts_ok k : forall a b, bd (2*P) k a -> bd (2*P) k b -> bd (4*P) k (ts p k a b) /\ forall f n, ev k (ts p k a b) f
    n = (ev k a f n - ev k b f n)%K.
Proof.
  assert (S : forall a b, to_Z a < 2*P -> to_Z b < 2*P -> to_Z (a+p+p-b)%uint63 < 4*P /\ ps (a+p+p-b)%uint63 = (ps a -
      ps b)%K).
  { intros a b A B. pose proof (to_Z_bounded b). destruct (add_k a p) as [E1 F1]; [lia|]. destruct (add_k (a+p) p) as
      [E2 F2]; [lia|].
    destruct (sub_k (a+p+p) b) as [E3 F3]; [lia|]. rewrite F3, F2, F1, ps_p. split; [lia|ring]. }
  induction k as [|k IH]; intros [a0 a1 a2 a3] [b0 b1 b2 b3] (A0&A1&A2&A3) (B0&B1&B2&B3); cbn [ts bd ev].
  - destruct (S a0 b0 A0 B0) as [? ->], (S a1 b1 A1 B1) as [? ->], (S a2 b2 A2 B2) as [? ->], (S a3 b3 A3 B3) as [? ->].
    split; [now repeat split|]. intros. ring.
  - destruct (IH _ _ A0 B0), (IH _ _ A1 B1), (IH _ _ A2 B2), (IH _ _ A3 B3). split; [now repeat split|]. intros f n.
    repeat match goal with H : forall f n, ev _ _ _ _ = _ |- _ => rewrite H; clear H end. ring.
Qed.
Variables f0 s0 : int.
Hypothesis Hf : to_Z f0 <= P /\ (om f0 * (l+l+l+l) = l)%K.
Hypothesis Hs : to_Z s0 <= P /\ (om s0 * rho = l)%K.
Lemma sn_ok k : to_Z (sn p q f0 s0 k) <= P /\ (om (sn p q f0 s0 k) * Nc k = l)%K.
Proof.
  destruct Hf as [F F'], Hs as [S S']. induction k as [|k [A B]]; [now split|]. cbn [sn Nc].
  destruct (mo_1 (sn p q f0 s0 k) f0) as [L E]; [lia..|]. split; [apply co_le; lia|]. unfold om at 1. rewrite co_k, E.
  transitivity (om (sn p q f0 s0 k) * Nc k * (om f0 * (l+l+l+l)))%K; [unfold om; ring|]. rewrite B, F'. ring.
Qed.
Definition pm k (e:K) (f:Z->K) n := (f n + e * f (n + sz k)%Z)%K.
Lemma ev_pm k j a e f n : ev j a (pm k e f) n = (ev j a f n + e * ev j a f (n + sz k)%Z)%K.
Proof.
  rewrite <-ev_sh, <-ev_mul. unfold pm. transitivity (ev j a (fun n => l * f n + l * (e * f (n + sz k)%Z)) n)%K;
    [apply ev_ext; intros; ring|]. rewrite ev_lin. ring.
Qed.
Lemma pm_ok k a0 a1 e z f n : (forall n, f (n + (sz k + sz k))%Z = f n) -> (e * e)%K = l ->
  (forall f n, ev k z f n = (ev k a0 f n + e * ev k a1 f n)%K) ->
  ev k z (pm k e f) n = pm k e (evl k [a0;a1] f) n.
Proof.
  intros F E Z. rewrite Z, !ev_pm. unfold pm. cbn [evl]. assert (ev k a1 f (n + sz k + sz k) = ev k a1 f n) as ->.
  { rewrite <-Z.add_assoc, <-ev_sh. apply ev_ext. intros. apply F. }
  ring [E].
Qed.
Theorem cy_ok g h k a b t : cy p q r i g h f0 s0 k a b = Some t -> Forall (bd P k) a -> Forall (bd P k) b ->
  length t = length a /\ Forall (bd (2*P) k) t /\ forall f, (forall n, f (n + Z.of_nat (length a) * sz k)%Z = f n) ->
  forall n, evl k t f n = evl k a (fun j => evl k b f j) n.
Proof.
  unfold cy. set (W := mk _ _ _ _ _). set (V := mk _ _ _ _ _). destruct (sn_ok k) as [S S']. set (s := sn _ _ _ _ _)
      in *. clearbody s W V.
  destruct (chk _ _ _ _ _ _ _ _) eqn:C; [|discriminate]. cbn [negb]. pose proof (bd_le P (8*P) k ltac:(lia)) as L8.
  pose proof (bd_le (2*P) (8*P) k ltac:(lia)) as L28. pose proof (bd_le (4*P) (8*P) k ltac:(lia)) as L48.
  destruct a as [|a0 [|a1 [|a2 a] ] ]; [discriminate|..].
  - destruct b as [|b0 [|? ?] ]; [discriminate| |discriminate]. intros E A B. injection E as <-.
    apply Forall_inv in A, B. destruct (cv_ok k W V r a0 b0 C ltac:(lia) (L8 _ A) (L8 _ B)) as [D H].
    destruct (sc_ok s k S _ (L28 _ D)) as [D' H']. split; [reflexivity|]. split; [now constructor|]. intros f F n. cbn
        [evl].
    assert (U : forall m, f (m + sz k)%Z = (om r * f m)%K).
    { intro m. rewrite om_r. transitivity (f m); [rewrite <-(F m); f_equal; cbn [length]; ring|ring]. }
    rewrite H', (H _ U).
    rewrite (ev_ext k a0 (fun j => ev k b0 f j + o)%K (fun j => ev k b0 f j) n) by (intros; ring).
    transitivity (om s * Nc k * ev k a0 (fun j => ev k b0 f j) n + o)%K; [ring|]. rewrite S'. ring.
  - destruct b as [|b0 [|b1 [|? ?] ] ]; [discriminate|discriminate| |discriminate]. set (W' := mt _ _ _ _). set (V' :=
      mt _ _ _ _).
    clearbody W' V'. destruct (chk p q r i k W' V' (p-r)) eqn:C'; [|discriminate]. cbn [negb]. intros E A B. injection
        E as <-.
    apply Forall_inv in A as A0. apply Forall_inv_tail, Forall_inv in A. apply Forall_inv in B as B0. apply
        Forall_inv_tail, Forall_inv in B.
    destruct (ta_ok P k ltac:(lia) a0 a1 A0 A) as [Da Ea]. destruct (ta_ok P k ltac:(lia) b0 b1 B0 B) as [Db Eb].
    destruct (ts_ok k a0 a1 (bd_le P (2*P) k ltac:(lia) _ A0) (bd_le P (2*P) k ltac:(lia) _ A)) as [Da' Ea'].
    destruct (ts_ok k b0 b1 (bd_le P (2*P) k ltac:(lia) _ B0) (bd_le P (2*P) k ltac:(lia) _ B)) as [Db' Eb'].
    pose proof (to_Z_bounded r) as Rb. destruct (sub_k p r Hr) as [R1 R2]. assert (Er : om (p-r)%uint63 = (- l)%K).
    { unfold om. rewrite R2, ps_p. transitivity (- om r)%K; [unfold om; ring|]. now rewrite om_r. }
    destruct (cv_ok k W V r _ _ C ltac:(lia) (L28 _ Da) (L28 _ Db)) as [Dx Hx].
    destruct (cv_ok k W' V' (p-r)%uint63 _ _ C' ltac:(lia) (L48 _ Da') (L48 _ Db')) as [Dy Hy].
    set (x := cv k W V r _ _) in *. set (y := cv k W' V' _ _ _) in *. clearbody x y.
    destruct (ta_ok (2*P) k ltac:(lia) x y Dx Dy) as [Dp Ep]. destruct (ts_ok k x y Dx Dy) as [Dm Em]. destruct Hf as
        [Hf1 Hf2].
    pose proof (to_Z_bounded s). pose proof (to_Z_bounded f0). destruct (add_k f0 f0) as [G1 G2]; [lia|].
    destruct (mo_2 s (f0+f0)) as [M1 M2]; [nia|]. set (s' := co p (mo (s*(f0+f0)))).
    assert (Ls : to_Z s' <= P) by (apply co_le; lia). assert (Es : (om s' * (l+l) * Nc k = l)%K).
    { unfold s', om. rewrite co_k, M2, G2. transitivity (om s * Nc k * (om f0 * (l+l+l+l)))%K; [unfold om; ring|].
        rewrite S', Hf2. ring. }
    clearbody s'. destruct (sc_ok s' k Ls _ (L48 _ ltac:(replace (4*P) with (2*(2*P)) by ring; exact Dp))) as [D1 H1].
    destruct (sc_ok s' k Ls _ (L48 _ Dm)) as [D2 H2]. split; [reflexivity|]. split; [now repeat constructor|]. intros
        f F n.
    assert (F' : forall n, f (n + (sz k + sz k))%Z = f n) by (intro m; rewrite <-(F m); f_equal; cbn [length]; ring).
    set (Bf := evl k [b0;b1] f). assert (FB : forall n, Bf (n + (sz k + sz k))%Z = Bf n).
    { intro m. unfold Bf. rewrite <-evl_sh. apply evl_ext. intros. apply F'. }
    assert (X : ev k x (pm k l f) n = (Nc k * pm k l (evl k [a0;a1] Bf) n)%K).
    { rewrite Hx. 2:{ intro m. rewrite om_r. unfold pm. rewrite <-Z.add_assoc, F'. ring. } f_equal.
      rewrite <-(pm_ok k a0 a1 l _ Bf n FB ltac:(ring) ltac:(intros; rewrite Ea; ring)). apply ev_ext. intros.
      apply pm_ok; [exact F'|ring|intros; rewrite Eb; ring]. }
    assert (Y : ev k y (pm k (-l)%K f) n = (Nc k * pm k (-l)%K (evl k [a0;a1] Bf) n)%K).
    { rewrite Hy. 2:{ intro m. rewrite Er. unfold pm. rewrite <-Z.add_assoc, F'. ring. } f_equal.
      rewrite <-(pm_ok k a0 a1 (-l)%K _ Bf n FB ltac:(ring) ltac:(intros; rewrite Ea'; ring)). apply ev_ext. intros.
      apply pm_ok; [exact F'|ring|intros; rewrite Eb'; ring]. }
    cbn [evl] in *. change (fun j => evl k [b0;b1] f j) with Bf in *. rewrite H1, H2, Ep, Em.
    rewrite ev_pm in X, Y. unfold pm in X, Y. cbn [evl] in X, Y.
    transitivity (om s' * (ev k x f n + l * ev k x f (n + sz k)%Z) + om s' * (ev k y f n + (-l) * ev k y f (n + sz
        k)%Z))%K; [ring|].
    rewrite X, Y. transitivity ((om s' * (l+l) * Nc k) * (ev k a0 Bf n + ev k a1 Bf (n + sz k)%Z))%K; [ring|]. rewrite
        Es. ring.
  - discriminate.
Qed.
End Ring.

(** ** Three primes *)
Local Open Scope uint63_scope.
(* p, -1/p mod 2^32, 2^32, a square root of -1, 1/4 and 2^64 mod p, all but the last times 2^32; roots of it and their
    inverses *)
Notation P1 := 167772161. Notation q1 := 167772159. Notation r1 := 100663271. Notation i1 := 141540158.
Notation f1 := 67108858. Notation s1 := 40265974.
Definition g1 := [141540158; 149475135; 162032582; 59544835; 91124156; 57623322; 66480670; 96235939; 39162952;
    140791668;
  31973092; 32091629; 47898004; 11214367; 122161621; 12045576; 79675201; 98646292; 28669812; 8697341; 2212495;
      93772283].
Definition h1 := [26232003; 73774127; 121523681; 134654082; 155470954; 80141545; 23736837; 38957322; 33871838; 45983754;
  81831389; 138756972; 92501131; 67466097; 18712476; 21658472; 78666289; 72634430; 135921190; 19953866; 65775271;
  148784669].
Notation P2 := 377487361. Notation q2 := 377487359. Notation r2 := 142606325. Notation i2 := 202203262.
Notation f2 := 318767102. Notation s2 := 97121569.
Definition g2 := [202203262; 300364952; 63080634; 184655169; 43209271; 245016470; 28041617; 353293736; 106541341;
  325493281; 94775492; 163418010; 242358993; 147895867; 344874852; 178744520; 100046656; 255422904; 297929053;
      241741683;
  110926313; 52036712].
Definition h2 := [175284099; 374019068; 167496743; 336340592; 101832889; 299064320; 260627786; 177766221; 215918849;
  177756159; 312490199; 137427380; 99914026; 301754854; 54494804; 121566845; 144024619; 233297482; 150613205; 185333755;
  346068279; 21660201].
Notation P3 := 469762049. Notation q3 := 469762047. Notation r3 := 67108855. Notation i3 := 380618853.
Notation f3 := 134217726. Notation s3 := 460175152.
Definition g3 := [380618853; 223445251; 64223341; 312795370; 353901262; 418037728; 125192272; 105570771; 335919116;
  366383620; 382616929; 439540985; 224256522; 284110353; 94001434; 419399998; 427563520; 83808376; 2858381; 166146621;
  448273572; 436644717].
Definition h3 := [89143196; 92128403; 281875043; 136209752; 203895901; 35663904; 106838953; 437603950; 369080988;
  158416349; 389522128; 242344025; 119382827; 71329898; 345428351; 4107583; 266281510; 258349095; 142211443; 142109772;
  59577133; 343825762].
Notation v12 := 256691385. Notation v13 := 52195769. Notation v23 := 341645080.
Notation u0 := 8388609. Notation u1 := 69206020. Notation u2 := 3.
Fixpoint ze k : T k := match k with O => N 0 0 0 0 | S k => let t := ze k in N t t t t end.
Notation h27 := 134217727.
Definition rd0 a := match a with
  | BigUintNil => (N 0 0 0 0, a)
  | BigUintCons x BigUintNil => (N (x land h27) ((x >> 27) land h27) 0 0, BigUintNil)
  | BigUintCons x (BigUintCons y a) => (N (x land h27) ((x >> 27) land h27) (y land h27) ((y >> 27) land h27), a) end.
Fixpoint rd k a : T k * BigUint := match k with O => rd0 a | S k => match a with BigUintNil => (ze (S k), a) | _ =>
  let (x,a) := rd k a in let (y,a) := rd k a in let (z,a) := rd k a in let (t,a) := rd k a in (N x y z t, a) end end.
Fixpoint rdl e k a : list (T k) * BigUint := match e with O => ([], a) | S e =>
  let (x,a) := rd k a in let (l,a) := rdl e k a in (x::l, a) end.
(* a digit from its residues; o0 and o1 carry *)
Definition dg {A} a b c o0 o1 (F:int->int->int->A) :=
  let x := co P1 a in let y := co P2 (mo P2 q2 ((b+P2+P2-x)*v12)) in
  let z := co P3 (mo P3 q3 ((mo P3 q3 ((c+P3+P3-x)*v13)+P3+P3-y)*v23)) in
  let n := x + y*P1 + z*u0 + o0 in let m := (n >> 27) + z*u1 + o1 in F (n land h27) (m land h27) ((m >> 27) + z*u2).
Definition out0 (a b c : q4 int) o0 o1 F := Eval cbv beta delta [dg mo co] in
  match a, b, c with N a0 a1 a2 a3, N b0 b1 b2 b3, N c0 c1 c2 c3 => dg a0 b0 c0 o0 o1 (fun d0 o0 o1 =>
    dg a1 b1 c1 o0 o1 (fun d1 o0 o1 => dg a2 b2 c2 o0 o1 (fun d2 o0 o1 => dg a3 b3 c3 o0 o1 (fun d3 o0 o1 =>
    BigUintCons (d0 + (d1 << 27)) (BigUintCons (d2 + (d3 << 27)) (F o0 o1)))))) end.
Fixpoint out k : T k -> T k -> T k -> int -> int -> (int->int->BigUint) -> BigUint := match k with O => out0
  | S k => fun a b c o0 o1 F => match a, b, c with N a0 a1 a2 a3, N b0 b1 b2 b3, N c0 c1 c2 c3 =>
    out k a0 b0 c0 o0 o1 (fun o0 o1 => out k a1 b1 c1 o0 o1 (fun o0 o1 => out k a2 b2 c2 o0 o1 (fun o0 o1 =>
    out k a3 b3 c3 o0 o1 F))) end end.
Fixpoint outl k a b c o0 o1 := match a, b, c with
  | x::a, y::b, z::c => out k x y z o0 o1 (outl k a b c) | _, _, _ => BigUintNil end.
(* the digits left of n after those of a *)
Fixpoint lft a n := match a with BigUintNil => Some n | BigUintCons _ a => if n <? 2 then None else lft a (n-2) end.
Fixpoint si k := match k with O => 4 | S k => 4 * si k end.
Definition ntm e k a b := if (k <=? 11)%nat && ((e =? 1)%nat || (e =? 2)%nat) then match lft a (if (e =? 1)%nat then
    si k else 2 * si k) with None => None | Some m => match lft b m with None => None | Some _ =>
  let a := fst (rdl e k a) in let b := fst (rdl e k b) in match cy P1 q1 r1 i1 g1 h1 f1 s1 k a b with None => None |
      Some x =>
  match cy P2 q2 r2 i2 g2 h2 f2 s2 k a b with None => None | Some y => match cy P3 q3 r3 i3 g3 h3 f3 s3 k a b with
      None => None
  | Some z => Some (outl k x y z 0 0) end end end end end else None.

(** *** Residues as a ring *)
Local Open Scope Z_scope.
Section Zn.
Variable n : Z.
Hypothesis Hn : n <> 0.
Record zn := Zn { zv : Z; zp : zv mod n = zv }.
Lemma zn_eq a b : zv a = zv b -> a = b.
Proof. destruct a as [a A], b as [b B]. cbn. intro E. destruct E. f_equal. apply Eqdep_dec.UIP_dec, Z.eq_dec. Qed.
Definition pn x := Zn (x mod n) (Z.mod_mod x n Hn).
Lemma pn_eq x y : pn x = pn y <-> x mod n = y mod n.
Proof. split; [intro E; now apply (f_equal zv) in E|intro; now apply zn_eq]. Qed.
Definition za a b := pn (zv a + zv b).
Definition zm' a b := pn (zv a * zv b).
Definition zs a b := pn (zv a - zv b).
Definition zo a := pn (- zv a).
Lemma pn_v a : pn (zv a) = a. Proof. apply zn_eq, zp. Qed.
Lemma pn_a x y : pn (x+y) = za (pn x) (pn y). Proof. apply zn_eq. apply Zplus_mod. Qed.
Lemma pn_m x y : pn (x*y) = zm' (pn x) (pn y). Proof. apply zn_eq. apply Zmult_mod. Qed.
Lemma zn_ring : ring_theory (pn 0) (pn 1) za zm' zs zo eq.
Proof.
  constructor; intros; apply zn_eq; unfold za, zm', zs, zo; cbn [zv pn];
    rewrite ?Zplus_mod_idemp_l, ?Zplus_mod_idemp_r, ?Zmult_mod_idemp_l, ?Zmult_mod_idemp_r; try (f_equal; ring);
    rewrite <-(zp x) at 2; f_equal; ring.
Qed.
End Zn.
Notation id := (fun x:Z => x).
Notation evz := (ev Z Z.add Z.mul id).
Notation evlz := (evl Z 0 Z.add Z.mul id).
Definition Zr : ring_theory 0 1 Z.add Z.mul Z.sub Z.opp eq := Zth.
Section One.
Variables p q r i f0 s0 : int.
Variable rho : Z.
Notation P := (to_Z p).
Hypothesis Hp : 0 < P <= 2^29.
Hypothesis Hq : (P * to_Z q + 1) mod 2^32 = 0.
Hypothesis Hb : to_Z r <= P /\ to_Z i <= P /\ to_Z f0 <= P /\ to_Z s0 <= P.
Hypothesis Hc : (2^32 * rho) mod P = 1 mod P /\ to_Z r mod P = 2^32 mod P /\ (to_Z i * rho * (to_Z i * rho)) mod P =
    -1 mod P /\
  (to_Z f0 * rho * 4) mod P = 1 mod P /\ (to_Z s0 * rho * rho) mod P = 1 mod P.
Lemma P0 : P <> 0. Proof. lia. Qed.
Notation pn := (pn P P0).
Notation zev := (ev (zn P) (za P P0) (zm' P P0) pn).
Notation zevl := (evl (zn P) (pn 0) (za P P0) (zm' P P0) pn).
Lemma ev_pn k : forall t f n, pn (evz k t f n) = zev k t (fun j => pn (f j)) n.
Proof. induction k as [|k IH]; intros [a b c e] f n; cbn [ev]; unfold ps; rewrite !pn_a, ?pn_m, ?IH; reflexivity. Qed.
Lemma evl_pn k t : forall f n, pn (evlz k t f n) = zevl k t (fun j => pn (f j)) n.
Proof. induction t as [|a t IH]; intros f n; cbn [evl]; [reflexivity|]. now rewrite pn_a, ev_pn, IH. Qed.
Theorem one_ok g h k a b t : cy p q r i g h f0 s0 k a b = Some t -> Forall (bd P k) a -> Forall (bd P k) b ->
  length t = length a /\ Forall (bd (2*P) k) t /\ forall f, (forall n, f (n + Z.of_nat (length a) * sz k) = f n) ->
  forall n, evlz k t f n mod P = evlz k a (fun j => evlz k b f j) n mod P.
Proof.
  intros E A B. destruct Hb as (Br&Bi&Bf&Bs), Hc as (C1&C2&C3&C4&C5).
  assert (M : forall x y, x mod P = y mod P -> pn x = pn y) by (intros; now apply pn_eq). apply M in C1, C2, C3, C4,
      C5. clear M.
  destruct (cy_ok (zn P) (pn 0) (pn 1) (za P P0) (zm' P P0) (zs P P0) (zo P P0) (zn_ring P P0) pn (pn_a P P0) (pn_m P
      P0)
    p q r i Hp Hq Br Bi (pn rho)) with (f0:=f0) (s0:=s0) (g:=g) (h:=h) (k:=k) (a:=a) (b:=b) (t:=t) as (L&D&H); try
        assumption.
  - apply pn_eq. rewrite Z.mod_same by lia. now rewrite Z.mod_0_l by lia.
  - now rewrite <-pn_m.
  - unfold ps. rewrite <-!pn_m, C3. apply pn_eq. cbn [zv BigNtt.pn]. now rewrite <-!Z.sub_0_l, Zminus_mod_idemp_r.
  - split; [assumption|]. unfold om, ps. rewrite <-!pn_a, <-!pn_m. exact C4.
  - split; [assumption|]. unfold om, ps. rewrite <-!pn_m. exact C5.
  - split; [exact L|]. split; [exact D|]. intros f F n. apply (pn_eq P P0). rewrite !evl_pn.
    rewrite H by (intro; now rewrite F). apply evl_ext. intros j _. exact (eq_sym (evl_pn k b f j)).
Qed.
End One.

(** *** Coefficients *)
Fixpoint cf k (R:Z->Z->Prop) : T k -> Z -> Prop := match k with
  | O => fun t n => let (a,b,c,e) := t in R n (to_Z a) /\ R (n+1) (to_Z b) /\ R (n+2) (to_Z c) /\ R (n+3) (to_Z e)
  | S k => fun t n => let (a,b,c,e) := t in let m := sz k in cf k R a n /\ cf k R b (n+m) /\ cf k R c (n+2*m) /\ cf k
      R e (n+3*m) end.
Definition dl m n := if n =? m then 1 else 0.
Lemma ev_0 k : forall t f n, (forall j, n <= j < n + sz k -> f j = 0) -> evz k t f n = 0.
Proof.
  induction k as [|k IH]; intros [a b c e] f n H; cbn [ev sz] in *.
  - rewrite !H by lia. ring.
  - pose proof (sz_pos k). rewrite !IH; [reflexivity|..]; intros; apply H; lia.
Qed.
Ltac dls := intros; unfold dl; match goal with |- context[?a =? ?b] => destruct (Z.eqb_spec a b); [try lia|try
    reflexivity] end.
Lemma sel k R : forall t n, (forall m, n <= m < n + sz k -> R m (evz k t (dl m) n)) -> cf k R t n.
Proof.
  induction k as [|k IH]; intros [a b c e] n H; cbn [ev sz cf] in *.
  - unfold dl, ps in H. repeat split; [specialize (H n)|specialize (H (n+1))|specialize (H (n+2))|specialize (H
      (n+3))]; specialize (H ltac:(lia));
      revert H; repeat match goal with |- context[?a =? ?b] => destruct (Z.eqb_spec a b); [try (exfalso; lia)|try
          (exfalso; lia)] end;
      match goal with |- R _ ?x -> R _ ?y => replace x with y by ring; trivial end.
  - pose proof (sz_pos k). repeat split; apply IH; intros m Hm; specialize (H m ltac:(lia)).
    + rewrite (ev_0 k b), (ev_0 k c), (ev_0 k e), !Z.add_0_r in H by dls. exact H.
    + rewrite (ev_0 k a), (ev_0 k c), (ev_0 k e), !Z.add_0_r in H by dls. exact H.
    + rewrite (ev_0 k a), (ev_0 k b), (ev_0 k e), !Z.add_0_r in H by dls. exact H.
    + rewrite (ev_0 k a), (ev_0 k b), (ev_0 k c), !Z.add_0_l in H by dls. exact H.
Qed.
Lemma evl_0 k t : forall f n, (forall j, n <= j < n + Z.of_nat (length t) * sz k -> f j = 0) -> evlz k t f n = 0.
Proof.
  pose proof (sz_pos k). induction t as [|a t IH]; intros f n Hf; cbn [evl length] in *; [reflexivity|]. rewrite ev_0,
      IH; [reflexivity|..];
    intros; apply Hf; lia.
Qed.
Fixpoint cfl k R t n := match t with [] => True | a::t => cf k R a n /\ cfl k R t (n + sz k) end.
Lemma sell k R t : forall n, (forall m, n <= m < n + Z.of_nat (length t) * sz k -> R m (evlz k t (dl m) n)) -> cfl k R
    t n.
Proof.
  pose proof (sz_pos k). induction t as [|a t IH]; intros n Hn; cbn [evl length cfl] in *; [exact I|]. split.
  - apply sel. intros m Hm. specialize (Hn m ltac:(lia)). rewrite (evl_0 k t) in Hn by dls. now rewrite Z.add_0_r in Hn.
  - apply IH. intros m Hm. specialize (Hn m ltac:(lia)). rewrite (ev_0 k a) in Hn by dls. exact Hn.
Qed.
(* one digit of b at most is read by a delta *)
Lemma ev_b k B K : 0 < B -> 0 <= K -> forall t f n, bd B k t -> (forall j, n <= j < n + sz k -> 0 <= f j <= K) -> 0 <=
    evz k t f n <= (B-1)*K*sz k.
Proof.
  intros HB HK. induction k as [|k IH]; intros [a b c e] f n D H; cbn [bd ev sz] in *.
  - destruct D as (Da&Db&Dc&De). unfold ps. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). pose proof
      (to_Z_bounded c).
    pose proof (to_Z_bounded e). pose proof (H n ltac:(lia)). pose proof (H (n+1) ltac:(lia)). pose proof (H (n+2)
        ltac:(lia)).
    pose proof (H (n+3) ltac:(lia)). assert (X : forall x y, 0 <= x < B -> 0 <= y <= K -> 0 <= x*y <= (B-1)*K) by
        (intros; nia).
    pose proof (X (to_Z a) (f n) ltac:(lia) ltac:(lia)). pose proof (X (to_Z b) (f (n+1)) ltac:(lia) ltac:(lia)).
    pose proof (X (to_Z c) (f (n+2)) ltac:(lia) ltac:(lia)). pose proof (X (to_Z e) (f (n+3)) ltac:(lia) ltac:(lia)).
        lia.
  - pose proof (sz_pos k). destruct D as (Da&Db&Dc&De). pose proof (IH a f n Da ltac:(intros; apply H; lia)).
    pose proof (IH b f (n+sz k) Db ltac:(intros; apply H; lia)). pose proof (IH c f (n+2*sz k) Dc ltac:(intros; apply
        H; lia)).
    pose proof (IH e f (n+3*sz k) De ltac:(intros; apply H; lia)). lia.
Qed.
Lemma hit k B : 0 < B -> forall t f n m, bd B k t -> (forall j, n <= j < n + sz k -> f j = dl m j) -> 0 <= evz k t f n
    < B.
Proof.
  intro HB. induction k as [|k IH]; intros [a b c e] f n m D H; cbn [bd ev sz] in *.
  - destruct D as (Da&Db&Dc&De). unfold ps. pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). pose proof
      (to_Z_bounded c).
    pose proof (to_Z_bounded e). rewrite !H by lia. unfold dl. repeat match goal with |- context[?a =? ?b] => destruct
        (Z.eqb_spec a b);
      [try (exfalso; lia)|try (exfalso; lia)] end; lia.
  - pose proof (sz_pos k). destruct D as (Da&Db&Dc&De).
    pose proof (IH a f n m Da ltac:(intros; apply H; lia)). pose proof (IH b f (n+sz k) m Db ltac:(intros; apply H;
        lia)).
    pose proof (IH c f (n+2*sz k) m Dc ltac:(intros; apply H; lia)). pose proof (IH e f (n+3*sz k) m De ltac:(intros;
        apply H; lia)).
    assert (Z0 : forall t n', n <= n' -> n' + sz k <= n + 4*sz k -> m < n' \/ n' + sz k <= m -> evz k t f n' = 0).
    { intros t n' L1 L2 L3. apply ev_0. intros j J. rewrite H by lia. dls. }
    destruct (Z_lt_ge_dec m (n + sz k)); [rewrite (Z0 b), (Z0 c), (Z0 e) by lia; lia|].
    destruct (Z_lt_ge_dec m (n + 2*sz k)); [rewrite (Z0 a), (Z0 c), (Z0 e) by lia; lia|].
    destruct (Z_lt_ge_dec m (n + 3*sz k)); [rewrite (Z0 a), (Z0 b), (Z0 e) by lia; lia|]. rewrite (Z0 a), (Z0 b), (Z0
        c) by lia. lia.
Qed.

(** *** Digits *)
Notation B := (2^27).
Lemma co_z p x : 0 < to_Z p <= 2^29 -> to_Z x < 2 * to_Z p -> to_Z (co p x) = to_Z x mod to_Z p.
Proof.
  intros Hp Hx. pose proof (to_Z_bounded x). unfold co. destruct (p <=? x)%uint63 eqn:E.
  - apply Uint63.leb_spec in E. rewrite sub_spec, Z.mod_small by (change wB with (2^63) in *; lia).
    apply (Z.mod_unique_pos _ _ 1); lia.
  - rewrite Z.mod_small; [reflexivity|]. split; [lia|]. apply Z.nle_gt. intro L. apply Uint63.leb_spec in L. congruence.
Qed.
Lemma ga p q s v A rho C : 0 < to_Z p <= 2^29 -> (to_Z p * to_Z q + 1) mod 2^32 = 0 -> (2^32 * rho) mod to_Z p = 1 mod
    to_Z p ->
  (to_Z v * A) mod to_Z p = 2^32 mod to_Z p -> to_Z s <= 8*to_Z p -> to_Z v <= to_Z p -> to_Z s mod to_Z p = (A * C)
      mod to_Z p ->
  to_Z (mo p q (s*v)) < 2 * to_Z p /\ to_Z (mo p q (s*v)) mod to_Z p = C mod to_Z p.
Proof.
  intros Hp Hq H1 H2 Ls Lv H3. set (P := to_Z p) in *.
  assert (A1 : to_Z s * to_Z v <= 2^32 * P /\ to_Z (s*v)%uint63 = to_Z s * to_Z v).
  { clear - Hp Ls Lv. clearbody P. pose proof (to_Z_bounded s). pose proof (to_Z_bounded v). assert (to_Z s * to_Z v
      <= 2^32 * P) by nia.
    split; [assumption|]. rewrite mul_spec. apply Z.mod_small. change wB with (2^63). nia. }
  destruct A1 as [A1 M]. assert (A2 : to_Z (s*v)%uint63 <= 2^62) by (clear - A1 M Hp; lia).
  destruct (mo_z p q p p Hp Hq (Z.le_refl _) (s*v) A2) as (m & E & L). fold P in E.
  split; [clear - A1 E L Hp M; fold P; nia|].
  rewrite M in E. set (y := to_Z (mo p q (s*v))) in *. assert (P <> 0) by lia.
  assert (W : forall x z, x mod P = z mod P -> exists e, x = z + P * e).
  { intros x z X. exists (x/P - z/P). pose proof (Z.div_mod x P). pose proof (Z.div_mod z P). lia. }
  apply W in H1 as [e1 H1], H2 as [e2 H2], H3 as [e3 H3].
  replace y with (C + (C*e1 + C*e2*rho + e3*to_Z v*rho + m*rho - y*e1) * P); [apply Z_mod_plus_full|].
  transitivity ((y*2^32)*rho - y*(P*e1)); [rewrite E, H3|transitivity (y*(2^32*rho) - y*(P*e1)); [ring|rewrite H1;
      ring] ].
  transitivity (C*(1 + P*e1) + P*(C*e2*rho + e3*to_Z v*rho + m*rho - y*e1)); [ring|]. rewrite <-H1.
  transitivity (C*(2^32+P*e2)*rho + P*(e3*to_Z v*rho + m*rho - y*e1)); [ring|]. rewrite <-H2. ring.
Qed.
Notation PP := (to_Z P1 * to_Z P2 * to_Z P3).
Lemma dg_ok a b c o0 o1 C : to_Z a < 2*to_Z P1 -> to_Z b < 2*to_Z P2 -> to_Z c < 2*to_Z P3 -> to_Z a mod to_Z P1 = C
    mod to_Z P1 ->
  to_Z b mod to_Z P2 = C mod to_Z P2 -> to_Z c mod to_Z P3 = C mod to_Z P3 -> 0 <= C < PP -> to_Z o0 < B -> to_Z o1 <
      2^32 ->
  exists d o0' o1', (forall A F, @dg A a b c o0 o1 F = F d o0' o1') /\ to_Z d < B /\ to_Z o0' < B /\ to_Z o1' < 2^32 /\
    C + to_Z o0 + B * to_Z o1 = to_Z d + B * (to_Z o0' + B * to_Z o1').
Proof.
  change (to_Z P1) with 167772161. change (to_Z P2) with 377487361. change (to_Z P3) with 469762049.
  intros La Lb Lc Ha Hb Hc HC L0 L1. unfold dg. cbv zeta. do 3 eexists. split; [reflexivity|].
  pose proof (to_Z_bounded a). pose proof (to_Z_bounded b). pose proof (to_Z_bounded c). pose proof (to_Z_bounded o0).
      pose proof (to_Z_bounded o1).
  assert (W : forall x z P, P <> 0 -> x mod P = z mod P -> exists e, x = z + P * e).
  { intros x z P HP X. exists (x/P - z/P). pose proof (Z.div_mod x P HP). pose proof (Z.div_mod z P HP). lia. }
  set (x := co P1 a). assert (X : to_Z x = C mod 167772161).
  { unfold x. rewrite co_z; [exact Ha|now split|exact La]. }
  clearbody x. set (C1 := C / 167772161). assert (E1 : C = 167772161 * C1 + to_Z x) by (rewrite X; apply Z.div_mod;
      discriminate).
  assert (X1 : 0 <= to_Z x < 167772161) by (rewrite X; apply Z.mod_pos_bound; reflexivity). clear X Ha.
  assert (B1 : 0 <= C1 < 377487361 * 469762049) by lia. clearbody C1.
  apply W in Hb as [e2 Hb], Hc as [e3 Hc]; [|discriminate..].
  set (y := co P2 _). assert (Y : to_Z y = C1 mod 377487361).
  { assert (S : to_Z (b+P2+P2-x)%uint63 = to_Z b + 2 * 377487361 - to_Z x).
    { rewrite sub_spec, !add_spec. change (to_Z P2) with 377487361. change wB with (2^63). rewrite !Z.mod_small by
        lia. ring. }
    unfold y. destruct (ga P2 q2 (b+P2+P2-x) v12 167772161 33177600 C1) as [G1 G2]; try (reflexivity || (split;
        [reflexivity|discriminate]) || discriminate).
    - rewrite S. change (to_Z P2) with 377487361. lia.
    - rewrite S. change (to_Z P2) with 377487361. replace (_ - _) with (167772161 * C1 + (e2+2) * 377487361) by lia.
        apply Z_mod_plus_full.
    - rewrite co_z; [exact G2|now split|exact G1]. }
  clearbody y. set (C2 := C1 / 377487361). assert (E2 : C1 = 377487361 * C2 + to_Z y) by (rewrite Y; apply Z.div_mod;
      discriminate).
  assert (Y1 : 0 <= to_Z y < 377487361) by (rewrite Y; apply Z.mod_pos_bound; reflexivity). clear Y Hb.
  assert (B2 : 0 <= C2 < 469762049) by lia. clearbody C2.
  assert (S : to_Z (c+P3+P3-x)%uint63 = to_Z c + 2 * 469762049 - to_Z x).
  { rewrite sub_spec, !add_spec. change (to_Z P3) with 469762049. change wB with (2^63). rewrite !Z.mod_small by lia.
      ring. }
  destruct (ga P3 q3 (c+P3+P3-x) v13 167772161 51380224 C1) as [G1 G2]; try (reflexivity || (split;
      [reflexivity|discriminate]) || discriminate).
  { rewrite S. change (to_Z P3) with 469762049. lia. }
  { rewrite S. change (to_Z P3) with 469762049. replace (_ - _) with (167772161 * C1 + (e3+2) * 469762049) by lia.
      apply Z_mod_plus_full. }
  clear S.
  set (t := mo P3 q3 _) in *. clearbody t. change (to_Z P3) with 469762049 in G1, G2. apply W in G2 as [e4 G2];
      [|discriminate].
  pose proof (to_Z_bounded t).
  set (z := co P3 _). assert (Z' : to_Z z = C2).
  { assert (S : to_Z (t+P3+P3-y)%uint63 = to_Z t + 2 * 469762049 - to_Z y).
    { rewrite sub_spec, !add_spec. change (to_Z P3) with 469762049. change wB with (2^63). rewrite !Z.mod_small by
        lia. ring. }
    unfold z. destruct (ga P3 q3 (t+P3+P3-y) v23 377487361 51380224 C2) as [G3 G4]; try (reflexivity || (split;
        [reflexivity|discriminate]) || discriminate).
    - rewrite S. change (to_Z P3) with 469762049. lia.
    - rewrite S. change (to_Z P3) with 469762049. replace (_ - _) with (377487361 * C2 + (e4+2) * 469762049) by lia.
        apply Z_mod_plus_full.
    - rewrite co_z; [|now split|exact G3]. rewrite G4. now apply Z.mod_small. }
  clearbody z. clear G1 G2 Hc W. set (n := (x + y*P1 + z*u0 + o0)%uint63).
  assert (N1 : to_Z n = to_Z x + to_Z y * 167772161 + to_Z z * to_Z u0 + to_Z o0).
  { unfold n. rewrite !add_spec, !mul_spec. change (to_Z P1) with 167772161. change wB with (2^63).
    set (u := to_Z u0). vm_compute in u. subst u. rewrite !Z.mod_small by lia. reflexivity. }
  set (m := ((n >> 27) + z*u1 + o1)%uint63). pose proof (to_Z_bounded n).
  assert (N2 : to_Z m = to_Z n / B + to_Z z * to_Z u1 + to_Z o1).
  { unfold m. rewrite !add_spec, !mul_spec, lsr_Z. change (to_Z 27) with 27. change wB with (2^63).
    set (u := to_Z u1). vm_compute in u. subst u. rewrite !Z.mod_small by (Z.div_mod_to_equations; lia). reflexivity. }
  pose proof (to_Z_bounded m). assert (N3 : to_Z ((m >> 27) + z*u2)%uint63 = to_Z m / B + to_Z z * 3).
  { rewrite add_spec, mul_spec, lsr_Z. change (to_Z 27) with 27. change wB with (2^63). change (to_Z u2) with 3.
    rewrite !Z.mod_small by (Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N3, !(land_spec' _ h27). change (to_Z h27) with (Z.ones 27). rewrite !Z.land_ones by lia.
  revert N1 N2. set (u := to_Z u0). vm_compute in u. subst u. set (u := to_Z u1). vm_compute in u. subst u. intros N1
      N2.
  clearbody n m. clear N3 HC. Z.div_mod_to_equations. lia.
Qed.
Definition X k := 2^(27 * sz k).
Lemma X_pos k : 0 < X k. Proof. pose proof (sz_pos k). apply Z.pow_pos_nonneg; lia. Qed.
Lemma X_S k : X (S k) = X k * X k * X k * X k.
Proof. pose proof (sz_pos k). unfold X. rewrite <-!Z.pow_add_r by lia. f_equal. cbn [sz]. ring. Qed.
Fixpoint sumz k (C:Z->Z) n := match k with O => C n + B * (C (n+1) + B * (C (n+2) + B * C (n+3)))
  | S k => let m := sz k in sumz k C n + X k * (sumz k C (n+m) + X k * (sumz k C (n+2*m) + X k * sumz k C (n+3*m))) end.
Lemma dig2 X Y a b : 0 <= a < X -> 0 <= b < Y -> 0 <= a + X*b < X*Y.
Proof. intros. nia. Qed.
Definition res p (C:Z->Z) n x := x mod to_Z p = C n mod to_Z p.
(* L are the digits written, and G what is still to come *)
Definition wr k V (G F:int->int->BigUint) o0 o1 := exists L o0' o1', toZ (G o0 o1) = L + X k * toZ (F o0' o1') /\ 0 <=
    L < X k /\
  to_Z o0' < B /\ to_Z o1' < 2^32 /\ V + to_Z o0 + B * to_Z o1 = L + X k * (to_Z o0' + B * to_Z o1').
Lemma pair_d d e : to_Z d < B -> to_Z e < B -> to_Z ((d + (e << 27)) land mask)%uint63 = to_Z d + B * to_Z e.
Proof.
  intros D E. pose proof (to_Z_bounded d). pose proof (to_Z_bounded e). rewrite mask_spec, add_spec, lsl_spec. change
      (to_Z 27) with 27.
  change wB with (2^63). rewrite (Z.mod_small (_ * _)), (Z.mod_small (_ + _)), Z.mod_small by lia. ring.
Qed.
Lemma out_ok k : forall a b c C n F o0 o1, bd (2*to_Z P1) k a -> bd (2*to_Z P2) k b -> bd (2*to_Z P3) k c -> cf k (res
    P1 C) a n ->
  cf k (res P2 C) b n -> cf k (res P3 C) c n -> (forall m, n <= m < n + sz k -> 0 <= C m < PP) -> to_Z o0 < B -> to_Z
      o1 < 2^32 ->
  wr k (sumz k C n) (fun o0 o1 => out k a b c o0 o1 F) F o0 o1.
Proof.
  induction k as [|k IH]; intros [a0 a1 a2 a3] [b0 b1 b2 b3] [c0 c1 c2 c3] C n F o0 o1; cbn [bd cf]; unfold res;
    intros (A0&A1&A2&A3) (B0&B1&B2&B3) (C0&C1&C2&C3) (A0'&A1'&A2'&A3') (B0'&B1'&B2'&B3') (C0'&C1'&C2'&C3') HC L0 L1.
  - cbn [sz] in HC.
    destruct (dg_ok a0 b0 c0 o0 o1 (C n) A0 B0 C0 A0' B0' C0' ltac:(apply HC; lia) L0 L1) as (d0&p0&t0&E0&D0&P0&T0&V0).
    destruct (dg_ok a1 b1 c1 p0 t0 (C (n+1)) A1 B1 C1 A1' B1' C1' ltac:(apply HC; lia) P0 T0) as
        (d1&p1&t1&E1&D1&P1&T1&V1).
    destruct (dg_ok a2 b2 c2 p1 t1 (C (n+2)) A2 B2 C2 A2' B2' C2' ltac:(apply HC; lia) P1 T1) as
        (d2&p2&t2&E2&D2&P2&T2&V2).
    destruct (dg_ok a3 b3 c3 p2 t2 (C (n+3)) A3 B3 C3 A3' B3' C3' ltac:(apply HC; lia) P2 T2) as
        (d3&p3&t3&E3&D3&P3&T3&V3).
    exists (to_Z d0 + B * (to_Z d1 + B * (to_Z d2 + B * to_Z d3))), p3, t3. change (out 0 (N a0 a1 a2 a3) (N b0 b1 b2
        b3) (N c0 c1 c2 c3) o0 o1 F) with
      (dg a0 b0 c0 o0 o1 (fun d0 o0 o1 => dg a1 b1 c1 o0 o1 (fun d1 o0 o1 => dg a2 b2 c2 o0 o1 (fun d2 o0 o1 => dg a3
          b3 c3 o0 o1
      (fun d3 o0 o1 => BigUintCons (d0 + (d1 << 27)) (BigUintCons (d2 + (d3 << 27)) (F o0 o1))))))%uint63).
    rewrite E0, E1, E2, E3. cbn [toZ]. rewrite !pair_d by assumption. change (X 0) with (B*B*B*B). change (2^54) with
        (B*B).
    pose proof (to_Z_bounded d0). pose proof (to_Z_bounded d1). pose proof (to_Z_bounded d2). pose proof (to_Z_bounded
        d3).
    split; [ring|]. split; [lia|]. split; [assumption|]. split; [assumption|]. cbn [sumz]. lia.
  - pose proof (sz_pos k). cbn [sz] in HC.
    set (F2 := fun o0 o1 => out k a3 b3 c3 o0 o1 F). set (F1 := fun o0 o1 => out k a2 b2 c2 o0 o1 F2).
    set (F0 := fun o0 o1 => out k a1 b1 c1 o0 o1 F1).
    destruct (IH a0 b0 c0 C n F0 o0 o1) as (d0&p0&t0&E0&D0&P0&T0&V0); [try assumption; intros; apply HC; lia..|].
    destruct (IH a1 b1 c1 C (n+sz k) F1 p0 t0) as (d1&p1&t1&E1&D1&P1&T1&V1); [try assumption; intros; apply HC; lia..|].
    destruct (IH a2 b2 c2 C (n+2*sz k) F2 p1 t1) as (d2&p2&t2&E2&D2&P2&T2&V2); [try assumption; intros; apply HC;
        lia..|].
    destruct (IH a3 b3 c3 C (n+3*sz k) F p2 t2) as (d3&p3&t3&E3&D3&P3&T3&V3); [try assumption; intros; apply HC;
        lia..|].
    cbv beta in E0, E1, E2, E3. exists (d0 + X k * (d1 + X k * (d2 + X k * d3))), p3, t3. rewrite X_S. pose proof
        (X_pos k).
    split; [change (toZ (out k a0 b0 c0 o0 o1 F0) = d0 + X k * (d1 + X k * (d2 + X k * d3)) + X k * X k * X k * X k *
        toZ (F p3 t3));
      rewrite E0; unfold F0; rewrite E1; unfold F1; rewrite E2; unfold F2; rewrite E3; ring|].
    split; [rewrite <-!Z.mul_assoc; repeat apply dig2; assumption|].
    split; [assumption|]. split; [assumption|]. cbn [sumz]. clear - V0 V1 V2 V3. nia.
Qed.
Fixpoint suml k (C:Z->Z) e n := match e with O => 0 | S e => sumz k C n + X k * suml k C e (n + sz k) end.
Lemma outl_ok k C : forall e a b c n o0 o1, length a = e -> length b = e -> length c = e -> Forall (bd (2*to_Z P1) k)
    a ->
  Forall (bd (2*to_Z P2) k) b -> Forall (bd (2*to_Z P3) k) c -> cfl k (res P1 C) a n -> cfl k (res P2 C) b n -> cfl k
      (res P3 C) c n ->
  (forall m, n <= m < n + Z.of_nat e * sz k -> 0 <= C m < PP) -> to_Z o0 < B -> to_Z o1 < 2^32 -> exists o, 0 <= o /\
  0 <= toZ (outl k a b c o0 o1) < X k ^ Z.of_nat e /\ suml k C e n + to_Z o0 + B * to_Z o1 = toZ (outl k a b c o0 o1)
      + X k ^ Z.of_nat e * o.
Proof.
  pose proof (sz_pos k) as Hs. pose proof (X_pos k) as Hx. induction e as [|e IH].
  - intros [|] [|] [|] n o0 o1; try discriminate. intros. exists (to_Z o0 + B * to_Z o1). pose proof (to_Z_bounded o0).
    pose proof (to_Z_bounded o1). cbn [suml outl toZ Z.of_nat]. rewrite Z.pow_0_r. lia.
  - intros [|a0 a] [|b0 b] [|c0 c] n o0 o1; try discriminate. cbn [length cfl]. intros La Lb Lc A B' C' (A0&A1)
      (B0&B1) (C0&C1) HC L0 L1.
    injection La as La. injection Lb as Lb. injection Lc as Lc. inversion_clear A. inversion_clear B'. inversion_clear
        C'.
    destruct (out_ok k a0 b0 c0 C n (outl k a b c) o0 o1) as (d&p&t&E1&D1&P'&T1&V1); [try assumption; intros; apply
        HC; lia..|].
    destruct (IH a b c (n + sz k) p t) as (o&O&R1&R2); [try assumption; intros; apply HC; lia..|]. exists o. split;
        [exact O|].
    cbn [outl suml]. cbv beta in E1. rewrite E1. replace (Z.of_nat (S e)) with (Z.of_nat e + 1) by lia. rewrite
        Z.pow_add_r, Z.pow_1_r by lia.
    pose proof (Z.pow_pos_nonneg (X k) (Z.of_nat e) Hx ltac:(lia)). clear - R1 R2 V1 D1 Hx H. nia.
Qed.

(** *** Reading *)
Fixpoint ln a := match a with BigUintNil => 0 | BigUintCons _ a => 1 + ln a end.
Lemma ln_ge a : 0 <= ln a. Proof. induction a; cbn [ln]; lia. Qed.
Notation wl x := (to_Z (x land h27)%uint63). Notation wh x := (to_Z ((x >> 27) land h27)%uint63).
Fixpoint el a (f:Z->Z) n := match a with BigUintNil => 0 | BigUintCons x a => wl x * f n + wh x * f (n+1) + el a f
    (n+2) end.
Lemma w_lt x : 0 <= to_Z (x land h27)%uint63 < B.
Proof. rewrite land_spec'. change (to_Z h27) with (Z.ones 27). rewrite Z.land_ones by lia. now apply Z.mod_pos_bound.
    Qed.
Lemma w_eq x : to_Z (x land mask)%uint63 = wl x + B * wh x.
Proof.
  rewrite mask_spec, !(land_spec' _ h27), lsr_Z. change (to_Z h27) with (Z.ones 27). change (to_Z 27) with 27. rewrite
      !Z.land_ones by lia.
  change (2^54) with (B*B). rewrite Z.rem_mul_r by lia. ring.
Qed.
Lemma rd_ok k : forall a, let (t,a') := rd k a in bd B k t /\ 2 * ln a' = Z.max 0 (2 * ln a - sz k) /\
  forall f n, evz k t f n + el a' f (n + sz k) = el a f n.
Proof.
  induction k as [|k IH]; intro a.
  - destruct a as [|x [|y a] ]; cbn [rd rd0 bd ln ev el sz]; unfold ps.
    + change (to_Z 0) with 0. split; [lia|]. split; [lia|]. intros. ring.
    + pose proof (w_lt x). pose proof (w_lt (x >> 27)%uint63). change (to_Z 0) with 0. split; [lia|]. split; [lia|].
        intros. ring.
    + pose proof (w_lt x). pose proof (w_lt (x >> 27)%uint63). pose proof (w_lt y). pose proof (w_lt (y >>
        27)%uint63). pose proof (ln_ge a).
      split; [lia|]. split; [lia|]. intros. replace (n+2+1) with (n+3) by ring. replace (n+2+2) with (n+4) by ring.
          ring.
  - pose proof (sz_pos k). assert (Z' : forall j, bd B j (ze j) /\ forall f n, evz j (ze j) f n = 0).
    { induction j as [|j [J J'] ]; cbn [ze bd ev]; [unfold ps; change (to_Z 0) with 0; split; [lia|intros; ring]|].
      split; [now repeat split|]. intros. rewrite !J'. reflexivity. }
    destruct a as [|w a]; [cbn [rd]; destruct (Z' (S k)) as [Z1 Z2]; split; [exact Z1|]; split; [cbn [ln sz]; lia|];
        intros; rewrite Z2; reflexivity|].
    cbn [rd]. set (a0 := BigUintCons w a). clearbody a0. clear w a.
    pose proof (IH a0) as H0. destruct (rd k a0) as [t0 a1]. pose proof (IH a1) as H1. destruct (rd k a1) as [t1 a2].
    pose proof (IH a2) as H2. destruct (rd k a2) as [t2 a3]. pose proof (IH a3) as H3. destruct (rd k a3) as [t3 a4].
    destruct H0 as (D0&L0&E0), H1 as (D1&L1&E1), H2 as (D2&L2&E2), H3 as (D3&L3&E3). cbn [bd ev sz]. split; [now
        repeat split|].
    split; [lia|]. intros f n. rewrite <-E0, <-E1, <-E2, <-E3. replace (n + sz k + sz k) with (n + 2*sz k) by ring.
    replace (n + 2*sz k + sz k) with (n + 3*sz k) by ring. replace (n + 3*sz k + sz k) with (n + 4*sz k) by ring. ring.
Qed.
Lemma rdl_ok k e : forall a, 2 * ln a <= Z.of_nat e * sz k -> let t := fst (rdl e k a) in length t = e /\ Forall (bd B
    k) t /\
  forall f n, evlz k t f n = el a f n.
Proof.
  pose proof (sz_pos k). induction e as [|e IH]; intros a La; cbn [rdl].
  - split; [reflexivity|]. split; [constructor|]. intros. destruct a as [|x a]; [reflexivity|]. cbn [ln] in La. pose
      proof (ln_ge a). lia.
  - pose proof (rd_ok k a) as R. destruct (rd k a) as [x a1]. destruct R as (D&L&E1). pose proof (ln_ge a1).
    specialize (IH a1 ltac:(lia)). destruct (rdl e k a1) as [t a2]. cbn [fst] in *. destruct IH as (L2&D2&E2). cbn
        [length evl].
    split; [now rewrite L2|]. split; [now constructor|]. intros. rewrite E2. apply E1.
Qed.
Lemma el_ext a : forall f g n, (forall j, n <= j < n + 2 * ln a -> f j = g j) -> el a f n = el a g n.
Proof.
  induction a as [|x a IH]; intros f g n H; cbn [el ln] in *; [reflexivity|]. pose proof (ln_ge a). rewrite !H, (IH f
      g) by (intros; apply H; lia) || lia.
  reflexivity.
Qed.
Lemma el_pw c a : forall n, 0 <= n -> el a (fun j => 2^(27*j) * c) n = 2^(27*n) * (toZ a * c).
Proof.
  induction a as [|x a IH]; intros n Hn; cbn [el toZ]; [ring|]. rewrite IH, w_eq by lia. replace (27*(n+2)) with
      (27*n+54) by ring.
  replace (27*(n+1)) with (27*n+27) by ring. rewrite !Z.pow_add_r by lia. change (2^54) with (B*B). ring.
Qed.
Lemma toZ_lt a : 0 <= toZ a < 2^(54 * ln a).
Proof.
  induction a as [|x a IH]; cbn [ln toZ]; [now split|]. pose proof (ln_ge a). replace (54*(1+ln a)) with (54+54*ln a)
      by ring.
  rewrite Z.pow_add_r by lia. rewrite mask_spec. pose proof (Z.mod_pos_bound (to_Z x) (2^54) ltac:(lia)). nia.
Qed.
Lemma lft_ok a : forall n m, lft a n = Some m -> to_Z m = to_Z n - 2 * ln a.
Proof.
  induction a as [|x a IH]; intros n m; cbn [lft ln]; [intro E; injection E as ->; ring|]. destruct (n <? 2)%uint63
      eqn:E; [discriminate|].
  intro H. rewrite (IH _ _ H), sub_spec. pose proof (to_Z_bounded n). assert (2 <= to_Z n).
  { apply Z.nlt_ge. intro L. change 2 with (to_Z 2) in L. apply ltb_spec in L. congruence. }
  rewrite Z.mod_small by (change (to_Z 2) with 2; lia). change (to_Z 2) with 2. ring.
Qed.
(** *** The product *)
Definition lin (L:(Z->Z)->Z) := (forall f g, (forall j, f j = g j) -> L f = L g) /\ forall u v f g, L (fun j => u * f
    j + v * g j) = u * L f + v * L g.
Lemma sumz_lin L k : lin L -> forall G n, sumz k (fun m => L (G m)) n = L (fun j => sumz k (fun m => G m j) n).
Proof.
  intros [H1 H2]. assert (A : forall c f g, L f + c * L g = L (fun j => f j + c * g j)).
  { intros. transitivity (1 * L f + c * L g); [ring|]. rewrite <-H2. apply H1. intro. ring. }
  induction k as [|k IH]; intros G n; cbn [sumz]; rewrite ?IH, !A; reflexivity.
Qed.
Lemma suml_lin L k : lin L -> forall G e n, suml k (fun m => L (G m)) e n = L (fun j => suml k (fun m => G m j) e n).
Proof.
  intros [H1 H2] G. induction e as [|e IH]; intro n; cbn [suml].
  - transitivity (0 * L (fun _ => 0) + 0 * L (fun _ => 0)); [ring|]. rewrite <-H2. now apply H1.
  - rewrite IH, (sumz_lin L k (conj H1 H2)). transitivity (1 * L (fun j => sumz k (fun m => G m j) n) + X k * L (fun j
      => suml k (fun m => G m j) e (n + sz k)));
      [ring|]. rewrite <-H2. apply H1. intro. ring.
Qed.
Lemma sumz_dl k i : forall n, sumz k (fun m => dl m i) n = if (n <=? i) && (i <? n + sz k) then 2^(27*(i-n)) else 0.
Proof.
  assert (T : forall n s c d u v, 0 <= s -> 0 <= c -> 0 <= d -> u = (if (n <=? i) && (i <? n + s) then 2^(27*(i-n))
      else 0) ->
    v = (if (n+s <=? i) && (i <? n + s + c) then 2^(27*(i-(n+s))) else 0) -> d = s + c ->
    u + 2^(27*s) * v = if (n <=? i) && (i <? n + d) then 2^(27*(i-n)) else 0).
  { intros n s c d u v Hs Hc Hd -> -> ->. repeat match goal with |- context[?a <=? ?b] => destruct (Z.leb_spec a b) |
      |- context[?a <? ?b] => destruct (Z.ltb_spec a b) end;
      cbn [andb]; try lia. rewrite Z.mul_0_l || idtac. all: try (rewrite Z.add_0_l, <-Z.pow_add_r by lia; f_equal;
          ring); try ring. }
  induction k as [|k IH]; intro n; cbn [sumz sz].
  - assert (D : forall m, dl m i = if (m <=? i) && (i <? m + 1) then 2^(27*(i-m)) else 0).
    { intro m. unfold dl. destruct (Z.eqb_spec i m); destruct (Z.leb_spec m i); destruct (Z.ltb_spec i (m+1)); cbn
        [andb]; try lia. subst. now rewrite Z.sub_diag. }
    change B with (2^(27*1)). apply (T n 1 3); try lia; [apply D|]. apply (T (n+1) 1 2); try lia; [apply D|].
    replace (n+1+1) with (n+2) by ring. apply (T (n+2) 1 1); try lia; [apply D|]. replace (n+2+1) with (n+3) by ring.
        apply D.
  - pose proof (sz_pos k). unfold X. apply (T n (sz k) (3*sz k)); try lia; [apply IH|]. apply (T (n+sz k) (sz k) (2*sz
      k)); try lia; [apply IH|].
    replace (n+sz k+sz k) with (n+2*sz k) by ring. apply (T (n+2*sz k) (sz k) (sz k)); try lia; [apply IH|].
    replace (n+2*sz k+sz k) with (n+3*sz k) by ring. apply IH.
Qed.
Lemma suml_dl k i : forall e n, suml k (fun m => dl m i) e n = if (n <=? i) && (i <? n + Z.of_nat e * sz k) then
    2^(27*(i-n)) else 0.
Proof.
  pose proof (sz_pos k). induction e as [|e IH]; intro n; cbn [suml].
  - destruct (Z.leb_spec n i), (Z.ltb_spec i (n + Z.of_nat 0 * sz k)); cbn [andb]; lia.
  - rewrite sumz_dl, IH. unfold X. replace (n + Z.of_nat (S e) * sz k) with (n + sz k + Z.of_nat e * sz k) by lia.
    repeat match goal with |- context[?a <=? ?b] => destruct (Z.leb_spec a b) | |- context[?a <? ?b] => destruct
        (Z.ltb_spec a b) end; cbn [andb]; try lia.
    rewrite Z.add_0_l, <-Z.pow_add_r by lia. f_equal. ring.
Qed.
Lemma ev_l k t : forall u v f g n, evz k t (fun j => u * f j + v * g j) n = u * evz k t f n + v * evz k t g n.
Proof. intros. apply (ev_lin Z 0 1 Z.add Z.mul Z.sub Z.opp Zth). Qed.
Lemma evl_l k t : forall u v f g n, evlz k t (fun j => u * f j + v * g j) n = u * evlz k t f n + v * evlz k t g n.
Proof. induction t as [|a t IH]; intros; cbn [evl]; [ring|]. rewrite ev_l, IH. ring. Qed.
Lemma evl_e k t f g n : (forall j, n <= j < n + Z.of_nat (length t) * sz k -> f j = g j) -> evlz k t f n = evlz k t g n.
Proof. apply evl_ext. Qed.
Lemma hitl k V : 0 < V -> forall t f n m, Forall (bd V k) t -> (forall j, n <= j < n + Z.of_nat (length t) * sz k -> f
    j = dl m j) ->
  0 <= evlz k t f n < V.
Proof.
  intro HV. pose proof (sz_pos k). induction t as [|a t IH]; intros f n m D Hf; cbn [evl length] in *; [lia|].
      inversion_clear D.
  destruct (Z_lt_ge_dec m (n + sz k)).
  - rewrite (evl_0 k t); [rewrite Z.add_0_r; apply (hit k V HV a f n m); [assumption|]; intros; apply Hf; lia|].
    intros. rewrite Hf by lia. dls.
  - rewrite (ev_0 k a); [apply (IH f _ m); [assumption|]; intros; apply Hf; lia|]. intros. rewrite Hf by lia. dls.
Qed.
Lemma evl_b k V K : 0 < V -> 0 <= K -> forall t f n, Forall (bd V k) t -> (forall j, n <= j < n + Z.of_nat (length t)
    * sz k -> 0 <= f j <= K) ->
  0 <= evlz k t f n <= (V-1)*K*sz k*Z.of_nat (length t).
Proof.
  intros HV HK. pose proof (sz_pos k). induction t as [|a t IH]; intros f n D Hf; cbn [evl length] in *; [lia|].
      inversion_clear D.
  pose proof (ev_b k V K HV HK a f n H0 ltac:(intros; apply Hf; lia)). pose proof (IH f (n + sz k) H1 ltac:(intros;
      apply Hf; lia)). lia.
Qed.
Lemma si_ok k : (k <= 11)%nat -> to_Z (si k) = sz k /\ to_Z (2 * si k)%uint63 = 2 * sz k /\ sz k <= 2^24.
Proof. intro. do 12 (destruct k as [|k]; [repeat split; discriminate|]). lia. Qed.
Lemma bd_f k V W t : V <= W -> Forall (bd V k) t -> Forall (bd W k) t.
Proof. intros L. apply Forall_impl. exact (bd_le V W k L). Qed.
Theorem ntm_ok e k a b c : ntm e k a b = Some c -> toZ c = toZ a * toZ b.
Proof.
  unfold ntm. destruct (_ && _) eqn:G; [|discriminate]. apply andb_prop in G as [G1 G2]. apply Nat.leb_le in G1.
  destruct (si_ok k G1) as (S1&S2&S3). pose proof (sz_pos k) as S0. set (M := Z.of_nat e * sz k).
  destruct (lft a _) as [m|] eqn:La; [|discriminate]. destruct (lft b m) as [m'|] eqn:Lb; [|discriminate]. apply
      lft_ok in La, Lb.
  assert (LM : 2 * ln a + 2 * ln b <= M /\ 0 < M <= 2^25).
  { pose proof (to_Z_bounded m'). apply orb_prop in G2 as [G|G]; apply Nat.eqb_eq in G; subst e; unfold M; cbn
      [Nat.eqb Z.of_nat] in *; lia. }
  clear La Lb G2. pose proof (ln_ge a). pose proof (ln_ge b). destruct (rdl_ok k e a ltac:(fold M; lia)) as (A1&A2&A3).
  destruct (rdl_ok k e b ltac:(fold M; lia)) as (B1&B2&B3). cbv zeta. set (ta := fst (rdl e k a)) in *. set (tb := fst
      (rdl e k b)) in *.
  destruct (cy P1 _ _ _ _ _ _ _ _ _ _) as [x|] eqn:E1; [|discriminate]. destruct (cy P2 _ _ _ _ _ _ _ _ _ _) as [y|]
      eqn:E2; [|discriminate].
  destruct (cy P3 _ _ _ _ _ _ _ _ _ _) as [z|] eqn:E3; [|discriminate]. intro E. injection E as <-.
  apply (one_ok P1 q1 r1 i1 f1 s1 6553600) in E1; [|repeat split; discriminate..|eapply bd_f; [|eassumption];
      discriminate|eapply bd_f; [|eassumption]; discriminate].
  apply (one_ok P2 q2 r2 i2 f2 s2 33177600) in E2; [|repeat split; discriminate..|eapply bd_f; [|eassumption];
      discriminate|eapply bd_f; [|eassumption]; discriminate].
  apply (one_ok P3 q3 r3 i3 f3 s3 51380224) in E3; [|repeat split; discriminate..|eapply bd_f; [|eassumption];
      discriminate|eapply bd_f; [|eassumption]; discriminate].
  destruct E1 as (X1&X2&X3), E2 as (Y1&Y2&Y3), E3 as (Z1&Z2&Z3). rewrite A1 in *. fold M in X3, Y3, Z3.
  set (Lf := fun f => evlz k ta (fun j => evlz k tb f j) 0). set (D := fun m j => dl m (j mod M)). set (C := fun m =>
      Lf (D m)).
  assert (DP : forall m n, D m (n + M) = D m n) by (intros m0 n; unfold D; rewrite <-(Z.mul_1_l M) at 1; now rewrite
      Z_mod_plus_full).
  assert (DE : forall x m, length x = e -> evlz k x (dl m) 0 = evlz k x (D m) 0).
  { intros w m0 W. apply evl_e. rewrite W. fold M. intros. unfold D. now rewrite Z.mod_small by lia. }
  assert (HC : forall m, 0 <= m < 0 + Z.of_nat e * sz k -> 0 <= C m < PP).
  { fold M. intros m0 Hm. assert (H1 : forall j, 0 <= j < 0 + Z.of_nat (length ta) * sz k -> 0 <= evlz k tb (D m0) j
      <= B - 1).
    { rewrite A1. fold M. intros j Hj. enough (0 <= evlz k tb (D m0) j < B) by lia.
      apply (hitl k B ltac:(lia) tb (D m0) j (if m0 <? j then m0 + M else m0) B2). rewrite B1. fold M. intros n Hn.
          unfold D, dl.
      assert (n mod M = if n <? M then n else n - M) as ->.
      { destruct (Z.ltb_spec n M); [now apply Z.mod_small; lia|]. symmetry. apply (Z.mod_unique_pos _ _ 1); lia. }
      destruct (Z.ltb_spec m0 j), (Z.ltb_spec n M); repeat match goal with |- context[?a =? ?b] => destruct
          (Z.eqb_spec a b) end; lia. }
    pose proof (evl_b k B (B-1) ltac:(lia) ltac:(lia) ta (fun j => evlz k tb (D m0) j) 0 A2 H1) as W. rewrite A1 in W.
    unfold C, Lf. split; [apply W|]. eapply Z.le_lt_trans; [apply W|]. rewrite <-(Z.mul_assoc _ (sz k)), (Z.mul_comm
        (sz k)). fold M.
    change (to_Z P1 * to_Z P2 * to_Z P3) with 29750909161552864427900929. lia. }
  assert (R : forall p w, length w = e -> (forall f, (forall n, f (n + M) = f n) -> forall n,
     evlz k w f n mod to_Z p = evlz k ta (fun j => evlz k tb f j) n mod to_Z p) -> cfl k (res p C) w 0).
  { intros p w W H1. apply sell. rewrite W. intros m0 _. unfold res. rewrite DE by exact W. apply H1. apply DP. }
  destruct (outl_ok k C e x y z 0 0%uint63 0%uint63 X1 Y1 Z1 X2 Y2 Z2 (R _ _ X1 X3) (R _ _ Y1 Y3) (R _ _ Z1 Z3) HC
      eq_refl eq_refl)
    as (o&O1&O2&O3).
  assert (LL : lin Lf).
  { split; unfold Lf.
    - intros f g E. apply evl_e. intros. apply evl_e. intros. apply E.
    - intros u v f g. rewrite <-evl_l. apply evl_e. intros. apply evl_l. }
  assert (V : suml k C e 0 = toZ a * toZ b).
  { unfold C. rewrite (suml_lin Lf k LL D). unfold Lf. rewrite A3.
    rewrite (el_ext a _ (fun j => 2^(27*j) * toZ b)); [rewrite el_pw by lia; change (2^(27*0)) with 1; ring|]. intros
        j Hj. cbv beta. rewrite B3.
    rewrite (el_ext b _ (fun j => 2^(27*j) * 1)); [rewrite el_pw by lia; ring|]. intros i Hi. unfold D. rewrite
        suml_dl. fold M.
    rewrite Z.mod_small by lia. destruct (Z.leb_spec 0 i), (Z.ltb_spec i (0+M)); cbn [andb]; try lia. rewrite
        Z.sub_0_r. ring. }
  rewrite V in O3. change (to_Z 0) with 0 in O3. rewrite Z.mul_0_r, !Z.add_0_r in O3.
  assert (XM : X k ^ Z.of_nat e = 2^(27*M)) by (unfold X, M; rewrite <-Z.pow_mul_r by lia; f_equal; ring). rewrite XM
      in *.
  assert (W : toZ a * toZ b < 2^(27*M)).
  { eapply Z.lt_le_trans; [|apply (Z.pow_le_mono_r 2 (54*ln a + 54*ln b)); lia]. rewrite Z.pow_add_r by lia.
    pose proof (toZ_lt a). pose proof (toZ_lt b). nia. }
  assert (0 <= toZ a * toZ b) by (pose proof (toZ_lt a); pose proof (toZ_lt b); nia).
  assert (o = 0) as ->; [|lia]. clear - O1 O2 O3 W H1. generalize dependent (2^(27*M)). intros. nia.
Qed.
