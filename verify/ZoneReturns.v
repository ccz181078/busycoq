(* 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF never halts: after about
   2.2*10^76 visits to the blank left end, E runs into the blank right end.
   Most of the run is a short zone (under 3000 cells) that moves right through
   P^M and leaves a block Bl^N behind. When the zone comes back to an earlier
   shape, the copies of P in between are taken many times at once. *)
From BusyCoq Require Import Individual62 HashTable.
From Coq Require Import PArray.
From Coq Require Import String List Lia NArith PeanoNat PrimInt63.
From Coq Require Uint63.
Import ListNotations BoundedConfig.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Definition tm := Eval compute in (TM_from_str "1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF").
Notation "x -->* y" := (x -[tm]->* y) (at level 40).
Notation word := (list sym).
Notation weqb := (list_eqb sym_eqb).

(* Runs inside a window. *)
Definition big := Nat.tail_mul 1000 1000.
(* The machine on written cells: l behind the head and r ahead of it. *)
Fixpoint goR (n:nat) (l r:word) (q:state) : T * bool :=
  match n, r with
  | _, [] => (Build_T l [] q R, true)
  | O, _ => (Build_T l r q R, false)
  | S n, m::r =>
    match q, m with
    | A,S0 => goR n (S1::l) r B | A,S1 => goL n (S0::r) l B
    | B,S0 => goR n (S1::l) r C | B,S1 => goL n (S1::r) l C
    | C,S0 => goL n (S1::r) l D | C,S1 => goR n (S1::l) r E
    | D,S0 => (Build_T l (m::r) q R, true) | D,S1 => goL n (S0::r) l A
    | E,S0 => goR n (S1::l) r E | E,S1 => goR n (S0::l) r F
    | F,S0 => goR n (S1::l) r A | F,S1 => goL n (S0::r) l F
    end
  end
with goL (n:nat) (l r:word) (q:state) : T * bool :=
  match n, r with
  | _, [] => (Build_T l [] q L, true)
  | O, _ => (Build_T l r q L, false)
  | S n, m::r =>
    match q, m with
    | A,S0 => goR n (S1::r) l B | A,S1 => goL n (S0::l) r B
    | B,S0 => goR n (S1::r) l C | B,S1 => goL n (S1::l) r C
    | C,S0 => goL n (S1::l) r D | C,S1 => goR n (S1::r) l E
    | D,S0 => (Build_T l (m::r) q L, true) | D,S1 => goL n (S0::l) r A
    | E,S0 => goR n (S1::r) l E | E,S1 => goR n (S0::r) l F
    | F,S0 => goR n (S1::r) l A | F,S1 => goL n (S0::l) r F
    end
  end.
Definition few n (x:T) := match sgn x with R => goR | L => goL end n (l x) (r x) (s x).
Fixpoint long (n:nat) (x:T) : T * bool :=
  match n with
  | O => few 1000 x
  | S n => let '(y,stop) := long n x in if stop then (y,stop) else long n y
  end.
Definition run x := let '(y,stop) := few 1000 x in if stop then y else fst (long 20 y).

(* A tape side: written cells, then powers followed by written cells. *)
Record pw := Pw { pword : word; plen : nat; pnum : N; plits : word }.

Fixpoint absorb (f c:nat) (l:word) (b:list pw) : word * list pw :=
  match f, b with
  | S f, Pw w n k m :: t =>
    if Nat.leb n c then
      if weqb (skipn (c-n) l) w then absorb f (c-n) (firstn (c-n) l) (Pw w n (N.succ k) m :: t)
      else (l,b)
    else (l,b)
  | _,_ => (l,b)
  end.

Fixpoint strip (f n:nat) (w l:word) (k:N) : N * word :=
  match f with
  | O => (k,l)
  | S f => if weqb (firstn n l) w then strip f n w (skipn n l) (N.succ k) else (k,l)
  end.

(* w^k in front of l and b. *)
Definition push (w:word) (n:nat) (k:N) (l:word) (b:list pw) : word * list pw :=
  let '(k,l) := strip (length l) n w l k in
  match b with
  | Pw w' n' k' m :: t =>
    if (Nat.eqb n n' && weqb (l ++ w') (w ++ l))%bool
    then ([], Pw w n (k+k') (l ++ m) :: t)
    else ([], Pw w n k l :: b)
  | [] => ([], [Pw w n k l])
  end.

Fixpoint refill (f h:nat) (l:word) (b:list pw) : word * list pw :=
  match f, b with
  | S f, Pw w n k m :: t =>
    if Nat.leb h (length l) then (l,b)
    else match k with
         | N0 => refill f h (l ++ m) t
         | _ => refill f h (l ++ w) (Pw w n (N.pred k) m :: t)
         end
  | _,_ => (l,b)
  end.

(* Written-out repeats become powers. *)
Fixpoint longest (a b:word) (i cur best at_:nat) : nat * nat :=
  match a, b with
  | x::a, y::b =>
    if sym_eqb x y then
      if Nat.ltb best (S cur) then longest a b (S i) (S cur) (S cur) (S i)
      else longest a b (S i) (S cur) best at_
    else longest a b (S i) 0 best at_
  | _,_ => (best,at_)
  end.
Fixpoint find_power (ps:list nat) (l:word) : option (nat * nat * nat) :=
  match ps with
  | [] => None
  | p::ps => let '(r,e) := longest l (skipn p l) 0 0 0 0 in
             if (Nat.leb (2*p) r && Nat.leb 96 (r+p))%bool then Some (e-r, p, Nat.div (r+p) p)
             else find_power ps l
  end.
Fixpoint fold_powers (f:nat) (l:word) (b:list pw) : word * list pw :=
  match f with
  | O => (l,b)
  | S f =>
    match find_power [8;16;32;64;128] l with
    | Some (i,p,k) =>
      let w := firstn p (skipn i l) in
      let z := skipn (i+k*p) l in
      if weqb (firstn i l ++ w^^k ++ z) l then
        let '(z,b) := fold_powers f z b in
        let '(z,b) := push w p (N.of_nat k) z b in
        fold_powers f (firstn i l ++ z) b
      else (l,b)
    | None => (l,b)
    end
  end.
Fixpoint repack (f:nat) (l:word) (b:list pw) : word * list pw :=
  match f, b with
  | S f, Pw w n k m :: t =>
    let '(m,t) := repack f m t in
    let '(m,t) := push w n k m t in
    fold_powers 9 (l ++ m) t
  | _,_ => fold_powers 9 l b
  end.

(* Eating copies: from (c, w^d) back to the same state, with v^j written
   behind c. Rules are found by a search and remembered. *)
Inductive rule := Eat (d:nat) (v:word) (j:nat) | Wait (i:nat).
Module SymHash <: HashableType.
  Definition K := sym. Definition K_hash := sym_hash.
  Definition K_eq := sym_eqb. Definition K_eq_spec := sym_eqb_spec.
End SymHash.
Module QHash <: HashableType.
  Definition K := state. Definition K_hash := q_hash.
  Definition K_eq := q_eqb. Definition K_eq_spec := q_eqb_spec.
End QHash.
Module DirHash <: HashableType.
  Definition K := dir. Definition K_hash := dir_hash.
  Definition K_eq := dir_eqb. Definition K_eq_spec := dir_eqb_spec.
End DirHash.
Module WordHash := ListHash SymHash.
Module QD := ProdHash QHash DirHash.
Module WW := ProdHash WordHash WordHash.
Module RuleKey := ProdHash QD WW.
Module RuleVal. Definition V := option rule. End RuleVal.
Module Rules := HashMap RuleKey RuleVal.

Fixpoint root (f:nat) (u:word) (j:nat) : word * nat :=
  match f with
  | O => (u,j)
  | S f =>
    let part q := firstn (Nat.div (length u) q) u in
    match find (fun q => weqb (part q ^^ q) u) [2;3;5;7] with
    | Some q => root f (part q) (j*q)
    | None => (u,j)
    end
  end.
Definition returns s sg (w c:word) d : option rule :=
  match run (Build_T c (w^^d) s sg) with
  | Build_T c' [] s' sg' =>
    if (q_eqb s s' && dir_eqb sg sg' && weqb c (firstn (length c) c'))%bool then
      let '(v,j) := root 20 (skipn (length c) c') 1 in
      if weqb (c ++ v^^j) c' then Some (Eat d v j) else None
    else None
  | _ => None
  end.
Fixpoint older s sg (w c:word) (seen:list (state*word)) (d:nat) : option (nat * rule) :=
  match seen with
  | [] => None
  | (s',c')::t =>
    if (q_eqb s s' && weqb c c')%bool then
      match returns s sg w c d with Some r => Some (d,r) | None => older s sg w c t (S d) end
    else older s sg w c t (S d)
  end.
Fixpoint search (f i h:nat) sg (w:word) (s:state) (l:word) seen : option rule :=
  match f with
  | O => None
  | S f =>
    let c := firstn h l in
    match older s sg w c seen 1 with
    | Some (d,r) => if Nat.eqb d i then Some r else Some (Wait (i-d))
    | None =>
      match run (Build_T l w s sg) with
      | Build_T l' [] s' sg' => if dir_eqb sg sg' then search f (S i) h sg w s' l' ((s,c)::seen) else None
      | _ => None
      end
    end
  end.
Definition find_rule (k:RuleKey.K) : option rule :=
  let '((s,sg),(w,c)) := k in
  match search 200 0 (length c) sg w s c [] with
  | Some (Eat d _ _) => returns s sg w c d
  | o => o
  end.

(* The zone. Left of it stands the block, right of it copies of P. *)
Definition Bl : word := [S1;S1;S0;S1;S0;S1;S1;S0].
Definition Br : word := [S0;S1;S1;S0;S1;S0;S1;S0].
Definition front : word := [S1;S1;S1;S1;S1;S0].
Fixpoint blocks (l:word) (j:N) : N * word :=
  match l with
  | S0::S1::S1::S0::S1::S0::S1::S0::t => blocks t (N.succ j)
  | _ => (j,l)
  end.
Module ChunksHash := ListHash Uint63_K.
Module ZoneHash := ProdHash WordHash ChunksHash.
Module SpotHash := ProdHash QHash ZoneHash.

(* Eight cells at a time: [dec c] is what stands in the chunk, left to right. *)
Definition bit (c i:int) : sym := if Uint63.eqb (Uint63.land (Uint63.lsr c i) 1) 0 then S0 else S1.
Definition dec (c:int) : word := map (bit c) [7;6;5;4;3;2;1;0]%uint63.
Definition enc (w:word) : int :=
  fold_left (fun c x => Uint63.add (Uint63.add c c) (match x with S0 => 0 | S1 => 1 end))%uint63 w 0%uint63.
Inductive ent := To (q:state) (d:dir) (c:int) | Stuck.
Definition one (q:state) (d:dir) (c:int) : ent :=
  match run (Build_T [] (match d with R => dec c | L => rev (dec c) end) q d) with
  | Build_T l [] q' d' =>
    let w := match d' with R => rev l | L => l end in
    if weqb (dec (enc w)) w then To q' d' (enc w) else Stuck
  | _ => Stuck
  end.
Fixpoint fill q d (n:nat) (i:int) (t:array ent) :=
  match n with O => t | S n => fill q d n (Uint63.succ i) t.[i<-one q d i] end.
Definition table := state -> array ent.
Definition mk (d:dir) : table :=
  let f q := fill q d 256 0%uint63 (make 256 Stuck) in
  let a := f A in let b := f B in let c := f C in let d := f D in let e := f E in let g := f F in
  fun q => match q with A => a | B => b | C => c | D => d | E => e | F => g end.
Definition rcells (cr:list int) : word := flat_map dec cr.
Definition lcells (cl:list int) : word := flat_map (fun c => rev (dec c)) cl.
Fixpoint cut (f:nat) (l:word) : word * list int :=
  match f with
  | O => (l,[])
  | S f => if Nat.leb 16 (length l) then
             let '(e,cl) := cut f (skipn 8 l) in (e, enc (rev (firstn 8 l)) :: cl)
           else (l,[])
  end.

(* The zone up to the moment it needs a new letter on the right, with the
   number of blocks taken (p) and left (k). The cells e next to the block are
   followed one by one ([edge]), the chunks cl and cr by the table. *)
Definition spot := (state * (word * list int))%type.
Fixpoint edge (f:nat) (x:T) (cr:list int) (p k:N) : option (spot * list int * N * N) :=
  match f with
  | O => None
  | S f =>
    match run x with
    | Build_T l [] s R => Some ((s, cut (length l) l), cr, p, k)
    | Build_T l [] s L =>
      let turn := if (q_eqb s A && weqb (firstn 4 l) [S0;S1;S0;S1])%bool
                  then Some (blocks (skipn 4 l) 0) else None in
      let short := match turn with Some (_,t) => Nat.ltb (length t) 8 | None => Nat.ltb (length l) 4 end in
      match short, cr with
      | true, c::cr => edge f (Build_T (l ++ dec c) [] s L) cr p k
      | _,_ => match turn, k with
               | Some (j,t), _ => edge f (Build_T front t C R) cr p (k+j)
               | None, N0 => edge f (Build_T l Bl s L) cr (N.succ p) N0
               | None, _ => edge f (Build_T l Bl s L) cr p (N.pred k)
               end
      end
    | _ => None
    end
  end.
(* From spot a to b with c copies of P: blocks n+p become n+q. *)
Record hop := Hop { hto : spot; hp : N; hq : N; hc : N }.
Module SegKey := ProdHash ChunksHash SpotHash.
Module SegVal. Definition V := option hop. End SegVal.
Module Segs := HashMap SegKey SegVal.

Inductive out := OutR (s:state) (cl:list int) | OutL (s:state) (cr:list int) | Nowhere.
Section tables.
Variables tR tL : table.
Fixpoint sweepR (f:nat) (s:state) (cl cr:list int) : out :=
  match f, cr with
  | _, [] => OutR s cl
  | O, _ => Nowhere
  | S f, c::cr => match (tR s).[c] with
                  | To s R c => sweepR f s (c::cl) cr
                  | To s L c => sweepL f s cl (c::cr)
                  | Stuck => Nowhere
                  end
  end
with sweepL (f:nat) (s:state) (cl cr:list int) : out :=
  match f, cl with
  | _, [] => OutL s cr
  | O, _ => Nowhere
  | S f, c::cl => match (tL s).[c] with
                  | To s R c => sweepR f s (c::cl) cr
                  | To s L c => sweepL f s cl (c::cr)
                  | Stuck => Nowhere
                  end
  end.
Fixpoint zone (f:nat) (s:state) (e:word) (cl cr:list int) (p k:N) : option (spot*N*N) :=
  match f with
  | O => None
  | S f =>
    match sweepR big s cl cr with
    | OutR s cl => Some ((s,(e,cl)),p,k)
    | OutL s cr => match edge big (Build_T [] e s L) cr p k with
                   | Some ((s,(e,cl)),cr,p,k) => zone f s e cl cr p k
                   | None => None
                   end
    | Nowhere => None
    end
  end.

Definition join (x y:hop) :=
  Hop (hto y) (hp x + (hp y - hq x)) (hq y + (hq x - hp y)) (hc x + hc y).
Definition copy (P:list int) (a:spot) : option hop :=
  let '(s,(e,cl)) := a in
  match zone big s e cl P 0 0 with
  | Some (b,p,q) => Some (Hop b p q 1)
  | None => None
  end.
Definition stopping (a:spot) : bool :=
  Uint63.eqb (Uint63.land (Uint63.lsr (fst (SpotHash.K_hash a)) 20%uint63) 63%uint63) 0%uint63.
Fixpoint stretch (f:nat) (P:list int) (x:hop) : option hop :=
  match copy P (hto x) with
  | None => None
  | Some y =>
    let z := join x y in
    if Nat.ltb 375 (length (snd (snd (hto z)))) then None
    else if stopping (hto z) then Some z
    else match f with O => Some z | S f => stretch f P z end
  end.
Definition seg (k:SegKey.K) : option hop := let '(P,a) := k in stretch 1000 P (Hop a 0 0 0).

Fixpoint repeat_hop (h:hop) (n:positive) : hop :=
  match n with
  | xH => h
  | xO n => repeat_hop (join h h) n
  | xI n => join h (repeat_hop (join h h) n)
  end.
Definition take (nb M:N) (h:hop) : option (spot*N*N) :=
  if (N.leb (hp h) nb && N.leb (hc h) M)%bool then Some (hto h, nb - hp h + hq h, M - hc h)%N else None.
Definition spot_eqb := SpotHash.K_eq.
Fixpoint walk (f:nat) (P:list int) (a:spot) (nb M:N) (mark:option (spot*hop)) (lam pow:nat) (m:Segs.hmap_t)
  : spot*N*N*Segs.hmap_t :=
  match f with
  | O => (a,nb,M,m)
  | S f =>
    if N.ltb M 3000 then (a,nb,M,m) else
    let '(h,m) := Segs.hmap_get_cached seg (P,a) m in
    match h with
    | None => (a,nb,M,m)
    | Some h =>
      match take nb M h with
      | None => (a,nb,M,m)
      | Some (a',N1,M1) =>
        match mark with
        | None => walk f P a' N1 M1 None 0 0 m
        | Some (b,x) =>
          let x := join x h in
          if spot_eqb a' b then
            match ((M1-2000)/hc x)%N with
            | N0 => walk f P a' N1 M1 None 0 0 m
            | Npos n => match take N1 M1 (repeat_hop x n) with
                        | Some (a2,N2,M2) => walk f P a2 N2 M2 None 0 0 m
                        | None => (a',N1,M1,m)
                        end
            end
          else match lam with
               | O => walk f P a' N1 M1 (Some (a',Hop a' 0 0 0)) pow (2*pow) m
               | S lam => walk f P a' N1 M1 (Some (b,x)) lam pow m
               end
        end
      end
    end
  end.
Fixpoint last_copies (f:nat) (P:list int) (a:spot) (nb M:N) : spot*N*N :=
  match f with
  | O => (a,nb,M)
  | S f =>
    if N.ltb M 300 then (a,nb,M) else
    match copy P a with
    | Some h => if Nat.ltb 100 (length (snd (snd (hto h)))) then (a,nb,M) else
                match take nb M h with
                | Some (a,nb,M) => last_copies f P a nb M
                | None => (a,nb,M)
                end
    | None => (a,nb,M)
    end
  end.

Fixpoint gather (f:nat) (l:word) (b:list pw) : option (word * pw * list pw) :=
  match f, b with
  | S f, Pw w n k m :: t =>
    if N.ltb 1000 k then Some (l, Pw w n k m, t)
    else gather f (l ++ w^^(N.to_nat k) ++ m) t
  | _,_ => None
  end.
Fixpoint wltb (a b:word) : bool :=
  match a,b with
  | S0::_,S1::_ => true | S1::_,S0::_ => false
  | _::a,_::b => wltb a b | _,_ => false
  end.
Fixpoint best_rot (f i:nat) (w best:word) (r:nat) : nat :=
  match f with
  | O => r
  | S f => let u := skipn i w ++ firstn i w in
           if wltb u best then best_rot f (S i) w u i else best_rot f (S i) w best r
  end.
Definition rot w := best_rot (length w) 0 w w 0.
Definition Bmin := let r := rot Br in skipn r Br ++ firstn r Br.

(* u^nb ++ e read as h ++ Bl^n ++ [1], up to blank cells. *)
Definition as_block (u:word) (nb:N) (e:word) : option (word * N) :=
  match nb, find (fun i => weqb (skipn i u ++ firstn i u) Bl) (seq 0 8) with
  | Npos _, Some i =>
    if eq_app_r0inf (skipn i u ++ e) [S1] then Some (firstn i u, N.pred nb)
    else if eq_app_r0inf (skipn i u ++ e) (Bl ++ [S1]) then Some (firstn i u, nb)
    else None
  | _,_ => None
  end.
Fixpoint chunks (f:nat) (w:word) : list int :=
  match f, w with S f, _::_ => enc (firstn 8 w) :: chunks f (skipn 8 w) | _,_ => [] end.
(* Left of the window Bl^nb, right of it r and b. *)
Definition through (l:word) (q:state) (nb:N) (r:word) (b:list pw) (m:Segs.hmap_t)
  : option (T * list pw * list pw) * Segs.hmap_t :=
  match gather 40 r b with
  | Some (z, Pw w n k e, t) =>
    let i := rot w in
    let P := skipn i w ++ firstn i w in
    let z := z ++ firstn i w in
    let j := Nat.modulo (length z) 8 in
    let z1 := skipn j z in
    let c1 := chunks (length z1) z1 in
    let cP := chunks (length P) P in
    if (weqb P Bmin || negb (weqb (rcells c1) z1 && weqb (rcells cP) P))%bool then (None,m) else
    match edge big (Build_T l (firstn j z) q R) c1 0 0 with None => (None,m) | Some ((q,(e0,cl)),cr,p,k0) =>
    match zone big q e0 cl cr p k0 with
    | Some (a,p,k0) =>
      if N.leb p nb then
        let '(a,N1,M,m) := walk big cP a (nb-p+k0) (N.pred k) (Some (a,Hop a 0 0 0)) 0 1 m in
        let '((q,(e0,cl)),N1,M) := last_copies big cP a N1 M in
        (Some (Build_T (lcells cl ++ e0) [] q R, [Pw Bl 8 N1 [S1]], Pw P n M (skipn i w ++ e) :: t), m)
      else (None,m)
    | None => (None,m)
    end end
  | _ => (None,m)
  end.

(* One move of the whole run. *)
Record run_state := St {
  win : T; lside : list pw; rside : list pw;
  rules : Rules.hmap_t; segs : Segs.hmap_t;
  fails : nat; wait : nat; count : nat; due : bool }.

Definition put (x:T) (bh ah:list pw) ru se fa wa co du :=
  match sgn x with
  | R => St x bh ah ru se fa wa co du
  | L => St x ah bh ru se fa wa co du
  end.
(* Apply a remembered rule with h cells of context. *)
Definition try_rule (h:nat) (y:T) (bh:list pw) (p:pw) (t:list pw) (ru:Rules.hmap_t) :=
  let '(l,bh) := refill 40 h (l y) bh in
  let c := firstn h l in
  let '(o,ru) := Rules.hmap_get_cached find_rule ((s y,sgn y),(pword p,c)) ru in
  match o with
  | Some (Eat d v j) =>
    let n := match d with 1 => pnum p | 2 => N.div2 (pnum p) | _ => N.div (pnum p) (N.of_nat d) end in
    if (N.eqb n 0 || Nat.eqb d 0)%bool then (None,ru) else
    let '(l2,bh) := push v (length v) (n*N.of_nat j) (skipn h l) bh in
    (Some (Build_T (c ++ l2) [] (s y) (sgn y), bh, Pw (pword p) (plen p) (pnum p - n*N.of_nat d) (plits p) :: t), ru)
  | _ => (None,ru)
  end.

(* The window y has reached the first written-out letter of p. *)
Definition load (y:T) (bh:list pw) (p:pw) (t:list pw) :=
  let 'Pw w n k m := p in
  match k with
  | N0 => put (Build_T (l y) m (s y) (sgn y)) bh t
  | _ => put (Build_T (l y) w (s y) (sgn y)) bh (Pw w n (N.pred k) m :: t)
  end.
Definition eat (y:T) (bh:list pw) (p:pw) (t:list pw) ru se fa wa co du : run_state :=
  if N.ltb (pnum p) 2 then load y bh p t ru se fa wa co du else
  match try_rule 12 y bh p t ru with
  | (Some (x,bh,ah),ru) => put x bh ah ru se fa wa co du
  | (None,ru) =>
    if N.leb (pnum p) 64 then load y bh p t ru se fa wa co du
    else if Nat.ltb (S fa) wa then load y bh p t ru se (S fa) wa co du
    else match try_rule 100 y bh p t ru with
    | (Some (x,bh,ah),ru) => put x bh ah ru se 0 1 co du
    | (None,ru) =>
      match try_rule 500 y bh p t ru with
      | (Some (x,bh,ah),ru) => put x bh ah ru se 0 1 co du
      | (None,ru) => load y bh p t ru se 0 (Nat.min 512 (2*wa)) co du
      end
    end
  end.
(* None: state E is at the blank right end. *)
Definition move (z:run_state) : option run_state :=
  let '(St x pl pr ru se fa wa co du) := z in
  let '(Build_T l0 r0 s0 sg) := run x in
  match r0 with _::_ => Some (St (Build_T l0 r0 s0 sg) pl pr ru se fa wa co du) | [] =>
  let '(ah,bh) := match sg with R => (pr,pl) | L => (pl,pr) end in
  let '(l1,bh) := let c := length l0 in absorb (S c) c l0 bh in
  match ah with
  | [] =>
    match s0, sg, co with
    | E, R, _ => None
    | _, L, O => let '(l1,bh) := repack 6 l1 bh in
                 Some (put (Build_T l1 [S0] s0 L) bh [] ru se fa wa 1000 true)
    | _, L, S co => Some (put (Build_T l1 [S0] s0 L) bh [] ru se fa wa co du)
    | _, R, _ => Some (put (Build_T l1 [S0] s0 R) bh [] ru se fa wa co du)
    end
  | p :: t =>
    match du, sg, bh, pnum p with
    | true, R, [Pw u _ nb e], N0 =>
      match as_block u nb e with
      | Some (h,nb) =>
        match through (l1 ++ h) s0 nb (plits p) t se with
        | (Some (x,pl,pr),se) => Some (St x pl pr ru se fa wa co false)
        | (None,se) => Some (put (Build_T l1 (plits p) s0 R) bh t ru se fa wa co false)
        end
      | None => Some (eat (Build_T l1 [] s0 sg) bh p t ru se fa wa co du)
      end
    | _,_,_,_ => Some (eat (Build_T l1 [] s0 sg) bh p t ru se fa wa co du)
    end
  end end.

Fixpoint many (n:nat) (z:run_state) : option run_state :=
  match n with
  | O => move z
  | S n => match many n z with Some z => many n z | None => None end
  end.
End tables.
Definition init := St (Build_T [] [S0] A R) [] [] (Rules.hmap_make 65536) (Segs.hmap_make 65536) 0 1 1000 false.

(* The checker is right. *)
Local Opaque big long.
Definition cf (s:state) (sg:dir) (a b:side) : state*tape :=
  match sg with L => b <{{s}} a | R => a {{s}}> b end.
Fixpoint den (b:list pw) : side :=
  match b with [] => const S0 | Pw w _ k m :: t => w^^(N.to_nat k) *> m *> den t end.

Lemma go_spec n : forall l r q (a b:side),
  (to_config (Build_T l r q R) a b -->* to_config (fst (goR n l r q)) a b) /\
  (to_config (Build_T l r q L) a b -->* to_config (fst (goL n l r q)) a b).
Proof.
  induction n as [|n IH]; intros l r q a b; split; destruct r as [|m r]; try constructor;
    cbn [goR goL]; destruct q, m; try constructor.
  all: match goal with |- to_config ?x ?u ?v -->* _ =>
    eapply evstep_step; [let H := constr:(step_spec tm x) in exact (H u v)|apply IH] end.
Qed.
Lemma few_spec n x (a b:side) : to_config x a b -->* to_config (fst (few n x)) a b.
Proof. destruct x as [l0 r0 s0 []]; apply go_spec. Qed.
Lemma long_spec n : forall x (a b:side), to_config x a b -->* to_config (fst (long n x)) a b.
Proof.
  induction n as [|n IH]; intros x a b; cbn [long]; [apply few_spec|].
  specialize (IH x a b) as H. destruct (long n x) as [y []]; [exact H|].
  eapply evstep_trans; [exact H|apply IH].
Qed.
Lemma run_to {x y} (a b:side) : run x = y -> to_config x a b -->* to_config y a b.
Proof.
  intros <-. unfold run. pose proof (few_spec 1000 x a b) as H. destruct (few 1000 x) as [y []]; [exact H|].
  eapply evstep_trans; [exact H|apply long_spec].
Qed.
Local Opaque run.
Lemma run_same {l0 r0 s0 sg l1 r1 s1} a b : run (Build_T l0 r0 s0 sg) = Build_T l1 r1 s1 sg ->
  cf s0 sg (l0 *> a) (r0 *> b) -->* cf s1 sg (l1 *> a) (r1 *> b).
Proof. destruct sg; intros H; [exact (run_to b a H)|exact (run_to a b H)]. Qed.

Lemma weqb_eq a b : weqb a b = true -> a = b.
Proof. destruct (list_eqb_spec sym_eqb a b sym_eqb_spec); congruence. Qed.

Lemma lpow_N_succ (w:word) k : w^^(N.to_nat (N.succ k)) = w ++ w^^(N.to_nat k).
Proof. rewrite Nnat.N2Nat.inj_succ. reflexivity. Qed.
Lemma lpow_snoc (w:word) n : w ++ w^^n = w^^n ++ w.
Proof. induction n; cbn; [now rewrite app_nil_r|]. now rewrite IHn at 1; rewrite app_assoc. Qed.
Lemma lpow_swap (a u v:word) n : a ++ u = v ++ a -> a ++ u^^n = v^^n ++ a.
Proof.
  intros H. induction n; cbn; [apply app_nil_r|].
  now rewrite app_assoc, H, <-app_assoc, IHn, app_assoc.
Qed.
Lemma skip_first n (l:word) a : firstn n l *> skipn n l *> a = l *> a.
Proof. now rewrite <-Str_app_assoc, firstn_skipn. Qed.

Definition D (x:word * list pw) : side := fst x *> den (snd x).
Lemma absorb_spec f : forall c l b, D (absorb f c l b) = l *> den b.
Proof.
  induction f as [|f IH]; intros c l [|[w n k m] t]; try reflexivity. cbn [absorb].
  destruct (Nat.leb n c); [|reflexivity].
  destruct (weqb (skipn (c-n) l) w) eqn:E; [|reflexivity]. apply weqb_eq in E.
  rewrite IH. cbn [den]. rewrite lpow_N_succ, !Str_app_assoc, <-E. apply skip_first.
Qed.
Lemma strip_spec f n w : forall l k k' l', strip f n w l k = (k',l') ->
  w^^(N.to_nat k) ++ l = w^^(N.to_nat k') ++ l'.
Proof.
  induction f as [|f IH]; cbn [strip]; intros l k k' l' H; [now inversion H|].
  destruct (weqb (firstn n l) w) eqn:E; [|now inversion H]. apply weqb_eq in E.
  rewrite <-(IH _ _ _ _ H), lpow_N_succ, lpow_snoc, <-app_assoc.
  rewrite <-E at 3. now rewrite firstn_skipn.
Qed.
Lemma push_spec w n k l b : D (push w n k l b) = w^^(N.to_nat k) *> l *> den b.
Proof.
  unfold push. destruct (strip _ _ _ _ _) as [k1 l1] eqn:E. apply strip_spec in E.
  rewrite <-(Str_app_assoc _ l), E.
  destruct b as [|[w' n' k' m] t]; cbn; rewrite ?Str_app_assoc; try reflexivity.
  destruct (Nat.eqb n n' && weqb (l1 ++ w') (w ++ l1))%bool eqn:F; cbn;
    rewrite ?Str_app_assoc; try reflexivity.
  apply andb_prop in F. destruct F as [_ F]. apply weqb_eq, (lpow_swap _ _ _ (N.to_nat k')) in F.
  rewrite Nnat.N2Nat.inj_add, lpow_add, Str_app_assoc. f_equal.
  now rewrite <-!Str_app_assoc, F.
Qed.
Lemma refill_spec f h : forall l b, D (refill f h l b) = l *> den b.
Proof.
  induction f as [|f IH]; intros l [|[w n k m] t]; try reflexivity. cbn [refill].
  destruct (Nat.leb h (length l)); [reflexivity|].
  destruct k; rewrite IH, Str_app_assoc; cbn [den]; [reflexivity|].
  pose proof (lpow_N_succ w (N.pred (N.pos p))) as H. rewrite N.succ_pred in H by discriminate.
  now rewrite H, Str_app_assoc.
Qed.
Lemma fold_powers_spec f : forall l b, D (fold_powers f l b) = l *> den b.
Proof.
  induction f as [|f IH]; intros l b; cbn [fold_powers]; [reflexivity|].
  destruct (find_power _ _) as [[[i p] k]|]; [|reflexivity].
  set (w := firstn p (skipn i l)). set (z := skipn (i+k*p) l).
  destruct (weqb _ l) eqn:E; [|reflexivity]. apply weqb_eq in E.
  pose proof (IH z b) as H1. destruct (fold_powers f z b) as [z1 b1].
  pose proof (push_spec w p (N.of_nat k) z1 b1) as H2. destruct (push _ _ _ _ _) as [z2 b2].
  unfold D in H1, H2. cbn [fst snd] in H1, H2.
  rewrite IH, Str_app_assoc, H2, H1, Nnat.Nat2N.id, <-!Str_app_assoc. now rewrite <-app_assoc, E.
Qed.
Lemma repack_spec f : forall l b, D (repack f l b) = l *> den b.
Proof.
  induction f as [|f IH]; intros l [|[w n k m] t]; cbn [repack]; try apply fold_powers_spec.
  pose proof (IH m t) as H1. destruct (repack f m t) as [m1 t1].
  pose proof (push_spec w n k m1 t1) as H2. destruct (push _ _ _ _ _) as [m2 t2].
  rewrite fold_powers_spec, Str_app_assoc. unfold D in H1, H2. cbn [fst snd] in H1, H2.
  now rewrite H2, H1.
Qed.

(* Rules. *)
Definition eats s sg (w c:word) (o:option rule) :=
  match o with
  | Some (Eat d v j) => forall a b, cf s sg (c *> a) (w^^d *> b) -->* cf s sg (c *> v^^j *> a) b
  | _ => True
  end.
Lemma returns_spec s sg w c d : eats s sg w c (returns s sg w c d).
Proof.
  unfold returns. destruct (run _) as [c' [|] s' sg'] eqn:E; [|exact I].
  destruct (q_eqb s s' && dir_eqb sg sg' && weqb c (firstn (length c) c'))%bool eqn:F; [|exact I].
  apply andb_prop in F. destruct F as [F _]. apply andb_prop in F. destruct F as [F1 F2].
  destruct (q_eqb_spec s s'); [subst s'|discriminate].
  destruct (dir_eqb_spec sg sg'); [subst sg'|discriminate].
  destruct (root _ _ _) as [v j]. destruct (weqb (c ++ v^^j) c') eqn:G; [|exact I].
  apply weqb_eq in G. subst c'. intros a b.
  pose proof (run_same a b E) as H. now rewrite Str_app_assoc in H.
Qed.
Lemma find_rule_spec s sg w c : eats s sg w c (find_rule ((s,sg),(w,c))).
Proof. unfold find_rule. destruct (search _ _ _ _ _ _ _ _) as [[|]|]; try exact I. apply returns_spec. Qed.
Lemma eat_many {s sg w c d v j} n a b : eats s sg w c (Some (Eat d v j)) ->
  cf s sg (c *> a) (w^^(n*d) *> b) -->* cf s sg (c *> v^^(n*j) *> a) b.
Proof.
  intros H. revert a. induction n as [|n IH]; intros a; [constructor|].
  cbn [Nat.mul]. rewrite (Nat.add_comm j), !lpow_add, !Str_app_assoc.
  eapply evstep_trans; [apply H|apply IH].
Qed.

(* The table. *)
Definition runs q d c o :=
  match o with
  | To q' d' c' => forall a b,
    match d with R => a {{q}}> dec c *> b | L => a <* rev (dec c) <{{q}} b end -->*
    match d' with R => a <* rev (dec c') {{q'}}> b | L => a <{{q'}} dec c' *> b end
  | Stuck => True
  end.
Lemma one_spec q d c : runs q d c (one q d c).
Proof.
  unfold one. destruct (run _) as [l [|] q' d'] eqn:E; [|exact I].
  destruct (weqb _ _) eqn:F; [|exact I]. apply weqb_eq in F.
  intros a b. pose proof (run_to a b E) as H. rewrite F.
  destruct d, d'; cbn in *; rewrite ?rev_involutive; exact H.
Qed.
Lemma fill_spec q d n : forall i t, (forall c, runs q d c t.[c]) -> forall c, runs q d c (fill q d n i t).[c].
Proof.
  induction n as [|n IH]; intros i t H; [exact H|]. apply IH. intros c.
  destruct (Uint63_K.K_eq_spec i c) as [<-|E]; [|now rewrite get_set_other].
  destruct (Uint63.ltb i (PArray.length t)) eqn:F.
  - rewrite get_set_same by exact F. apply one_spec.
  - rewrite get_out_of_bounds, default_set, <-(get_out_of_bounds _ t i F); [apply H|].
    now rewrite length_set.
Qed.
Lemma mk_spec q d c : runs q d c (mk d q).[c].
Proof. destruct q; apply fill_spec; intros; rewrite get_make; exact I. Qed.
Lemma dec_enc w : length w = 8 -> dec (enc w) = w.
Proof.
  do 8 (destruct w as [|[] w]; try discriminate); destruct w; try discriminate; reflexivity.
Qed.
Lemma lcells_cons c cl : lcells (c::cl) = rev (dec c) ++ lcells cl.
Proof. reflexivity. Qed.
Local Arguments firstn : simpl never.
Local Arguments skipn : simpl never.
Lemma cut_spec f : forall l e cl, cut f l = (e,cl) -> lcells cl ++ e = l.
Proof.
  induction f as [|f IH]; intros l e cl H; [now inversion H|]. cbn [cut] in H.
  destruct (Nat.leb 16 (length l)) eqn:E; [|now inversion H]. apply Nat.leb_le in E.
  destruct (cut f (skipn 8 l)) as [e' cl'] eqn:F. injection H as <- <-.
  rewrite lcells_cons, <-app_assoc.
  rewrite dec_enc by (rewrite length_rev; apply firstn_length_le; lia).
  now rewrite rev_involutive, (IH _ _ _ F), firstn_skipn.
Qed.

(* The bounce at the block. *)
Definition BN (n:N) : side := Bl^^(N.to_nat n) *> [S1] *> const S0.
Lemma bounce_in n : forall a b, cf A L ([S0;S1;S0;S1] *> a) (Bl^^n *> b) -->* cf A L ([S0;S1;S0;S1] *> Br^^n *> a) b.
Proof.
  induction n as [|n IH]; intros a b; [constructor|]. cbn [lpow]. rewrite !Str_app_assoc.
  eapply evstep_trans; [|rewrite <-(Str_app_assoc Br), lpow_snoc, Str_app_assoc; apply IH].
  apply (@run_same [S0;S1;S0;S1] Bl A L ([S0;S1;S0;S1]++Br) [] A). vm_compute. reflexivity.
Qed.
Lemma bounce_out n : forall a b, cf C R (front *> a) (Br^^n *> b) -->* cf C R (front *> Bl^^n *> a) b.
Proof.
  induction n as [|n IH]; intros a b; [constructor|]. cbn [lpow]. rewrite !Str_app_assoc.
  eapply evstep_trans; [|rewrite <-(Str_app_assoc Bl), lpow_snoc, Str_app_assoc; apply IH].
  apply (@run_same front Br C R (front++Bl) [] C). vm_compute. reflexivity.
Qed.
Lemma blanks : const S0 = [S0;S0] *> const S0.
Proof. cbn. now rewrite <-!const_unfold. Qed.
Lemma bounce n j a : cf A L ([S0;S1;S0;S1] *> Br^^(N.to_nat j) *> a) (BN n) -->* cf C R (front *> BN (n+j)) a.
Proof.
  unfold BN. eapply evstep_trans; [apply bounce_in|].
  rewrite <-(Str_app_assoc (Br^^_)), <-lpow_add, <-Nnat.N2Nat.inj_add.
  eapply evstep_trans; [|apply bounce_out].
  rewrite blanks at 1.
  apply (@run_to (Build_T [S0;S1;S0;S1] [S1;S0;S0] A L) (Build_T (front++[S1]) [] C R) (const S0)).
  vm_compute. reflexivity.
Qed.
Lemma BN_succ n : (0 < n)%N -> BN n = Bl *> BN (N.pred n).
Proof. intros H. unfold BN. rewrite <-(N.succ_pred n) at 1 by lia. now rewrite lpow_N_succ, Str_app_assoc. Qed.
Lemma blocks_spec a : forall l j j' t, blocks l j = (j',t) ->
  Br^^(N.to_nat j) *> l *> a = Br^^(N.to_nat j') *> t *> a.
Proof.
  fix IH 1. intros l j j' t H.
  do 8 (destruct l as [|[] l]; try (now inversion H)). cbn [blocks] in H.
  rewrite <-(IH _ _ _ _ H), lpow_N_succ, lpow_snoc, Str_app_assoc. reflexivity.
Qed.

(* The zone. *)
Definition Sp (a:spot) (n:N) (r:side) := let '(s,(e,cl)) := a in cf s R (lcells cl *> e *> BN n) r.
Lemma edge_spec f : forall x cr p k a cr' p' k', edge f x cr p k = Some (a,cr',p',k') ->
  (p <= p')%N /\ forall n r, (p' <= n)%N ->
  to_config x (BN (n-p+k)) (rcells cr *> r) -->* Sp a (n-p'+k') (rcells cr' *> r).
Proof.
  induction f as [|f IH]; intros x cr p k a cr' p' k' H; [discriminate|]. cbn [edge] in H.
  destruct (run x) as [l [|] s sg] eqn:E; [|now destruct sg].
  assert (G : forall y cr1 p1 k1, edge f y cr1 p1 k1 = Some (a,cr',p',k') -> (p <= p1)%N ->
    (forall n r, (p1 <= n)%N -> to_config (Build_T l [] s sg) (BN (n-p+k)) (rcells cr *> r) -->*
      to_config y (BN (n-p1+k1)) (rcells cr1 *> r)) ->
    (p <= p')%N /\ forall n r, (p' <= n)%N ->
    to_config x (BN (n-p+k)) (rcells cr *> r) -->* Sp a (n-p'+k') (rcells cr' *> r)).
  { intros y cr1 p1 k1 Hy Hp Hs. destruct (IH _ _ _ _ _ _ _ _ Hy) as [H1 H2].
    split; [lia|]. intros n r Hn. eapply evstep_trans; [apply (run_to _ _ E)|].
    eapply evstep_trans; [apply Hs; lia|apply H2, Hn]. }
  destruct sg.
  - match type of H with context [if (q_eqb s A && ?b)%bool then ?u else ?v] =>
      set (turn := if (q_eqb s A && b)%bool then u else v) in H end.
    assert (T : match turn with Some (j,t) => s = A /\
      forall r, l *> r = [S0;S1;S0;S1] *> Br^^(N.to_nat j) *> t *> r | None => True end).
    { subst turn. destruct (q_eqb s A && _)%bool eqn:F; [|exact I].
      apply andb_prop in F. destruct F as [F1 F2]. apply weqb_eq in F2.
      destruct (blocks (skipn 4 l) 0) as [j t] eqn:B. split; [now destruct (q_eqb_spec s A)|].
      intros r. rewrite <-(blocks_spec r _ _ _ _ B), <-F2. cbn [N.to_nat lpow]. symmetry. apply skip_first. }
    destruct (match turn with Some (_,t) => _ | None => _ end), cr as [|c cr];
    [|apply G in H; [exact H|lia|]; intros n r _; unfold to_config; rewrite !Str_app_assoc; constructor| |];
    (destruct turn as [[j t]|]; [|destruct k as [|k]]; (apply G in H; [exact H|lia|]; intros n r Hn);
      [destruct T as [-> T]; unfold to_config; rewrite T, N.add_assoc; apply bounce| |];
      rewrite BN_succ by lia; unfold to_config;
      match goal with |- context [BN ?a] => match goal with |- _ -->* ?z => match z with context [BN ?b] =>
        replace b with a by lia end end end; constructor).
  - destruct (cut _ _) as [e cl] eqn:F. injection H as <- <- <- <-. apply cut_spec in F. split; [lia|].
    intros n r Hn. eapply evstep_trans; [apply (run_to _ _ E)|]. cbn. rewrite <-Str_app_assoc, F. constructor.
Qed.

Section tables.
Variables tR tL : table.
Hypothesis HR : forall q c, runs q R c (tR q).[c].
Hypothesis HL : forall q c, runs q L c (tL q).[c].
Definition after o (e:side) (r:side) c :=
  match o with
  | OutR s cl => c -->* cf s R (lcells cl *> e) r
  | OutL s cr => c -->* cf s L (rcells cr *> r) e
  | Nowhere => True
  end.
Lemma after_step o e r c c' : c -->* c' -> after o e r c' -> after o e r c.
Proof. intros H. destruct o; cbn; [..|trivial]; intros H'; eapply evstep_trans; eassumption. Qed.
Lemma sweep_spec f : forall s cl cr e r,
  after (sweepR tR tL f s cl cr) e r (cf s R (lcells cl *> e) (rcells cr *> r)) /\
  after (sweepL tR tL f s cl cr) e r (cf s L (rcells cr *> r) (lcells cl *> e)).
Proof.
  induction f as [|f IH]; intros s cl cr e r; (split; [destruct cr as [|c cr]|destruct cl as [|c cl]]);
    cbn [sweepR sweepL]; try constructor.
  - pose proof (HR s c) as H. destruct (tR s).[c] as [q [] c'|]; [| |exact I];
      (eapply after_step; [|apply IH]); unfold lcells, rcells; cbn [flat_map]; rewrite !Str_app_assoc; apply H.
  - pose proof (HL s c) as H. destruct (tL s).[c] as [q [] c'|]; [| |exact I];
      (eapply after_step; [|apply IH]); unfold lcells, rcells; cbn [flat_map]; rewrite !Str_app_assoc; apply H.
Qed.
Lemma zone_spec f : forall s e cl cr p k a p' k', zone tR tL f s e cl cr p k = Some (a,p',k') ->
  (p <= p')%N /\ forall n r, (p' <= n)%N -> Sp (s,(e,cl)) (n-p+k) (rcells cr *> r) -->* Sp a (n-p'+k') r.
Proof.
  induction f as [|f IH]; intros s e cl cr p k a p' k' H; [discriminate|]. cbn [zone] in H.
  assert (S : forall n r, after (sweepR tR tL big s cl cr) (e *> BN n) r (Sp (s,(e,cl)) n (rcells cr *> r)))
    by (intros; apply sweep_spec).
  destruct (sweepR _ _ _ _ _ _) as [s1 cl1|s1 cr1|]; [| |discriminate].
  - injection H as <- <- <-. split; [lia|]. intros n r Hn. apply S.
  - destruct (edge big _ _ _ _) as [[[[[s2 [e2 cl2]] cr2] p2] k2]|] eqn:E; [|discriminate].
    apply edge_spec in E. destruct E as [E1 E2]. apply IH in H. destruct H as [H1 H2].
    split; [lia|]. intros n r Hn. eapply evstep_trans; [apply S|].
    eapply evstep_trans; [apply (E2 n r); lia|apply H2, Hn].
Qed.

Definition hops P a h := forall n r, (hp h <= n)%N ->
  Sp a n (rcells P^^(N.to_nat (hc h)) *> r) -->* Sp (hto h) (n - hp h + hq h) r.
Lemma hops_nil P a : hops P a (Hop a 0 0 0).
Proof. intros n r _. cbn. rewrite N.sub_0_r, N.add_0_r. constructor. Qed.
Lemma join_spec P a x y : hops P a x -> hops P (hto x) y -> hops P a (join x y).
Proof.
  intros H1 H2 n r Hn. cbn in *. rewrite Nnat.N2Nat.inj_add, lpow_add, Str_app_assoc.
  eapply evstep_trans; [apply H1; lia|].
  replace (n - (hp x + (hp y - hq x)) + (hq y + (hq x - hp y)))%N
    with (n - hp x + hq x - hp y + hq y)%N by lia. apply H2. lia.
Qed.
Lemma copy_spec P a h : copy tR tL P a = Some h -> hops P a h.
Proof.
  destruct a as [s [e cl]]. unfold copy. destruct (zone _ _ _ _ _ _ _ _ _) as [[[b p] q]|] eqn:E; [|discriminate].
  intros H. injection H as <-. apply zone_spec in E. destruct E as [_ E]. intros n r Hn.
  specialize (E n r Hn). rewrite N.sub_0_r, N.add_0_r in E. cbn [hc hto hp hq].
  change (N.to_nat 1) with 1. cbn [lpow]. rewrite app_nil_r. exact E.
Qed.
Lemma stretch_spec P a f : forall x h, hops P a x -> stretch tR tL f P x = Some h -> hops P a h.
Proof.
  induction f as [|f IH]; intros x h Hx H; cbn [stretch] in H;
    (destruct (copy tR tL P (hto x)) as [y|] eqn:E; [|discriminate]);
    apply copy_spec in E; pose proof (join_spec _ _ _ _ Hx E) as Hj;
    (destruct (Nat.ltb _ _); [discriminate|]); destruct (stopping _); try (now inversion H; subst);
    now apply IH in H.
Qed.
Lemma repeat_hop_spec P a n : forall h, hops P a h -> hto h = a ->
  hops P a (repeat_hop h n) /\ hto (repeat_hop h n) = a.
Proof.
  induction n as [n IH|n IH|]; intros h H E; cbn [repeat_hop]; [| |now split];
    (destruct (IH (join h h)) as [H1 H2]; [apply join_spec; [|rewrite E]; exact H|exact E|]); [|now split].
  split; [|exact H2]. apply join_spec; [|rewrite E]; assumption.
Qed.

(* [a] with [n] blocks and [M] copies of P goes on to [x]. *)
Definition goes P a (n M:N) (x:spot*N*N) := let '(b,n',M') := x in
  forall r, Sp a n (rcells P^^(N.to_nat M) *> r) -->* Sp b n' (rcells P^^(N.to_nat M') *> r).
Lemma goes_refl P a n M : goes P a n M (a,n,M).
Proof. intros r. constructor. Qed.
Lemma goes_trans P a n M b n' M' x : goes P a n M (b,n',M') -> goes P b n' M' x -> goes P a n M x.
Proof. destruct x as [[c n2] M2]. intros H1 H2 r. eapply evstep_trans; [apply H1|apply H2]. Qed.
Lemma take_spec P a n M h x : hops P a h -> take n M h = Some x -> goes P a n M x /\ fst (fst x) = hto h.
Proof.
  unfold take. intros H E. destruct (N.leb _ _ && N.leb _ _)%bool eqn:F; [|discriminate]. injection E as <-.
  apply andb_prop in F. destruct F as [F1 F2]. apply N.leb_le in F1, F2. split; [|reflexivity].
  intros r. replace M with (hc h + (M - hc h))%N at 1 by lia.
  rewrite Nnat.N2Nat.inj_add, lpow_add, Str_app_assoc. apply H, F1.
Qed.
Lemma seg_spec P a h : seg tR tL (P,a) = Some h -> hops P a h.
Proof. unfold seg. apply stretch_spec, hops_nil. Qed.
Local Opaque seg.
Lemma walk_spec P f : forall a n M mark lam pow m x m',
  walk tR tL f P a n M mark lam pow m = (x,m') -> Segs.cache_WF (seg tR tL) m ->
  match mark with Some (b,h) => hops P b h /\ hto h = a | None => True end ->
  Segs.cache_WF (seg tR tL) m' /\ goes P a n M x.
Proof.
  induction f as [|f IH]; intros a n M mark lam pow m x m' H W K; cbn [walk] in H.
  { injection H as <- <-. split; [exact W|apply goes_refl]. }
  destruct (N.ltb M 3000). { injection H as <- <-. split; [exact W|apply goes_refl]. }
  pose proof (Segs.hmap_get_cached_spec (seg tR tL) (P,a) m W) as C.
  destruct (Segs.hmap_get_cached _ _ _) as [o m1]. destruct C as [C W1].
  destruct o as [h|]; [|injection H as <- <-; split; [exact W1|apply goes_refl]].
  symmetry in C. apply seg_spec in C.
  destruct (take n M h) as [[[a1 n1] M1]|] eqn:E; [|injection H as <- <-; split; [exact W1|apply goes_refl]].
  apply (take_spec P a) in E; [|exact C]. destruct E as [E Ea]. cbn in Ea. subst a1.
  assert (G : forall m2, Segs.cache_WF (seg tR tL) m2 /\ goes P (hto h) n1 M1 x ->
    Segs.cache_WF (seg tR tL) m2 /\ goes P a n M x)
    by (intros m2 [G1 G2]; split; [exact G1|eapply goes_trans; [exact E|exact G2]]).
  apply G. clear G.
  destruct mark as [[b y]|]; [|now apply (IH _ _ _ _ _ _ _ _ _ H)].
  destruct K as [K1 K2]. subst a. pose proof (join_spec _ _ _ _ K1 C) as J.
  destruct (spot_eqb _ _) eqn:F.
  - pose proof (SpotHash.K_eq_spec (hto h) b : Bool.reflect _ (spot_eqb _ _)) as Z.
    rewrite F in Z. inversion Z as [E1|]. rewrite E1 in *.
    destruct (_ / _)%N as [|c]; [now apply (IH _ _ _ _ _ _ _ _ _ H)|].
    destruct (repeat_hop_spec _ _ c _ J E1) as [R1 R2].
    destruct (take n1 M1 _) as [[[a2 n2] M2]|] eqn:E2;
      [|injection H as <- <-; split; [exact W1|apply goes_refl]].
    apply (take_spec P b) in E2; [|exact R1]. destruct E2 as [E2 Ea]. cbn in Ea. subst a2.
    destruct (IH _ _ _ _ _ _ _ _ _ H W1 I) as [G1 G2]. split; [exact G1|].
    eapply goes_trans; [exact E2|exact G2].
  - destruct lam; apply (IH _ _ _ _ _ _ _ _ _ H W1); (split; [|reflexivity]); [apply hops_nil|exact J].
Qed.
Lemma last_copies_spec P f : forall a n M, goes P a n M (last_copies tR tL f P a n M).
Proof.
  induction f as [|f IH]; intros a n M; cbn [last_copies]; [apply goes_refl|].
  destruct (N.ltb M 300); [apply goes_refl|].
  destruct (copy tR tL P a) as [h|] eqn:C; [|apply goes_refl]. apply copy_spec in C.
  destruct (Nat.ltb _ _); [apply goes_refl|].
  destruct (take n M h) as [[[a1 n1] M1]|] eqn:E; [|apply goes_refl].
  apply (take_spec P a) in E; [|exact C]. eapply goes_trans; [apply E|apply IH].
Qed.

(* The whole move. *)
Lemma gather_spec f : forall l b z w n k e t, gather f l b = Some (z,Pw w n k e,t) ->
  (0 < k)%N /\ l *> den b = z *> w^^(N.to_nat k) *> e *> den t.
Proof.
  induction f as [|f IH]; intros l [|[w1 n1 k1 m1] t1] z w n k e t H; try discriminate.
  cbn [gather] in H. destruct (N.ltb 1000 k1) eqn:E.
  - injection H as <- <- <- <- <- <-. apply N.ltb_lt in E. split; [lia|reflexivity].
  - apply IH in H. rewrite !Str_app_assoc in H. exact H.
Qed.
Lemma lpow_cut i (w:word) k : (0 < k)%N ->
  w^^(N.to_nat k) = firstn i w ++ (skipn i w ++ firstn i w)^^(N.to_nat (N.pred k)) ++ skipn i w.
Proof.
  intros H. rewrite <-(N.succ_pred k) at 1 by lia. rewrite lpow_N_succ, lpow_snoc.
  rewrite app_assoc, <-lpow_rotate_list', firstn_skipn, <-app_assoc, firstn_skipn. reflexivity.
Qed.
Lemma as_block_spec u nb e h n : as_block u nb e = Some (h,n) ->
  u^^(N.to_nat nb) *> e *> const S0 = h *> BN n.
Proof.
  unfold as_block. destruct nb as [|p]; [discriminate|].
  destruct (find _ _) as [i|] eqn:F; [|discriminate]. apply find_some in F. destruct F as [_ F].
  apply weqb_eq in F. intros H.
  rewrite (lpow_cut i u) by lia. rewrite F, !Str_app_assoc, <-(Str_app_assoc (skipn i u)).
  destruct (eq_app_r0inf (skipn i u ++ e) [S1]) eqn:G.
  - injection H as <- <-. rewrite (eq_app_r0inf_spec _ _ G : _ *> const S0 = _). reflexivity.
  - destruct (eq_app_r0inf _ (Bl ++ [S1])) eqn:G2; [|discriminate]. injection H as <- <-.
    rewrite (eq_app_r0inf_spec _ _ G2 : _ *> const S0 = _), Str_app_assoc, (BN_succ (N.pos p)) by lia. unfold BN.
    now rewrite <-(Str_app_assoc Bl (Bl^^_)), lpow_snoc, Str_app_assoc.
Qed.
Lemma goes_words cP P (H : rcells cP = P) a n M b n' M' r : goes cP a n M (b,n',M') ->
  Sp a n (P^^(N.to_nat M) *> r) -->* Sp b n' (P^^(N.to_nat M') *> r).
Proof. subst P. intros G. apply G. Qed.
Lemma through_spec l q nb r b m o m' : through tR tL l q nb r b m = (o,m') ->
  Segs.cache_WF (seg tR tL) m -> Segs.cache_WF (seg tR tL) m' /\
  match o with
  | Some (x,pl,pr) => cf q R (l *> BN nb) (r *> den b) -->* to_config x (den pl) (den pr)
  | None => True
  end.
Proof.
  unfold through. intros H W.
  destruct (gather 40 r b) as [[[z [w n k e]] t]|] eqn:G; [|injection H as <- <-; now split].
  apply gather_spec in G. destruct G as [Hk G].
  set (i := rot w) in *. set (P := skipn i w ++ firstn i w) in *.
  set (z0 := z ++ firstn i w) in *. set (j := Nat.modulo (length z0) 8) in *.
  set (c1 := chunks _ (skipn j z0)) in *. set (cP := chunks _ P) in *.
  destruct (weqb P Bmin || _)%bool eqn:F; [injection H as <- <-; now split|].
  apply Bool.orb_false_elim in F. destruct F as [_ F]. apply Bool.negb_false_iff, andb_prop in F.
  destruct F as [F1 F2]. apply weqb_eq in F1, F2.
  destruct (edge big _ _ _ _) as [[[[[q1 [e1 cl]] cr] p] k0]|] eqn:E; [|injection H as <- <-; now split].
  apply edge_spec in E. destruct E as [E0 E].
  destruct (zone _ _ _ _ _ _ _ _ _) as [[[a p1] k1]|] eqn:Z; [|injection H as <- <-; now split].
  apply zone_spec in Z. destruct Z as [Z0 Z].
  destruct (N.leb p1 nb) eqn:L; [|injection H as <- <-; now split]. apply N.leb_le in L.
  destruct (walk _ _ _ _ _ _ _ _ _ _ _) as [[[a2 n2] M2] m2] eqn:K.
  apply walk_spec in K; [|exact W|split; [apply hops_nil|reflexivity]]. destruct K as [K1 K2].
  pose proof (last_copies_spec cP big a2 n2 M2) as K3.
  destruct (last_copies _ _ _ _ _ _ _) as [[[q3 [e3 cl3]] n3] M3]. injection H as <- <-.
  split; [exact K1|]. pose proof (goes_trans _ _ _ _ _ _ _ _ K2 K3) as K4. clear K2 K3.
  rewrite G. set (Y := skipn i w *> e *> den t).
  assert (U : z *> w^^(N.to_nat k) *> e *> den t = firstn j z0 *> rcells c1 *> P^^(N.to_nat (N.pred k)) *> Y).
  { rewrite F1, skip_first, (lpow_cut i w k Hk). unfold z0, P, Y. now rewrite !Str_app_assoc. }
  rewrite U. eapply evstep_trans.
  { specialize (E nb (P^^(N.to_nat (N.pred k)) *> Y)). rewrite N.sub_0_r, N.add_0_r in E. apply E. lia. }
  eapply evstep_trans; [apply (Z nb); exact L|].
  eapply evstep_trans; [apply (goes_words _ _ F2 _ _ _ _ _ _ _ K4)|].
  cbn [den to_config Sp lpow]. unfold Y. rewrite !Str_app_assoc. constructor.
Qed.
Definition conf z := to_config (win z) (den (lside z)) (den (rside z)).
Definition good z := Rules.cache_WF find_rule (rules z) /\ Segs.cache_WF (seg tR tL) (segs z).
Definition at_ (x:T) bh ah := cf (s x) (sgn x) (l x *> den bh) (r x *> den ah).
(* From configuration g, z is reached and its caches are right. *)
Definition gets g z := good z /\ g -->* conf z.
Lemma put_spec g x bh ah ru se fa wa co du :
  Rules.cache_WF find_rule ru -> Segs.cache_WF (seg tR tL) se -> g -->* at_ x bh ah ->
  gets g (put x bh ah ru se fa wa co du).
Proof. intros H1 H2 H. destruct x as [? ? ? []]; (split; [now split|exact H]). Qed.
Lemma try_rule_spec h y bh p t ru o ru' : try_rule h y bh p t ru = (o,ru') -> r y = [] ->
  Rules.cache_WF find_rule ru -> Rules.cache_WF find_rule ru' /\
  match o with Some (x,bh',ah') => at_ y bh (p::t) -->* at_ x bh' ah' | None => True end.
Proof.
  unfold try_rule. intros H Hr W.
  pose proof (refill_spec 40 h (l y) bh) as F. destruct (refill 40 h (l y) bh) as [l1 bh1].
  pose proof (Rules.hmap_get_cached_spec find_rule ((s y,sgn y),(pword p,firstn h l1)) ru W) as C.
  destruct (Rules.hmap_get_cached _ _ _) as [o1 ru1]. destruct C as [C W1].
  assert (K : eats (s y) (sgn y) (pword p) (firstn h l1) o1) by (rewrite C; apply find_rule_spec). clear C.
  destruct o1 as [[d v j|]|]; try (injection H as <- <-; now split).
  destruct (N.eqb _ 0 || Nat.eqb d 0)%bool eqn:Z; [injection H as <- <-; now split|].
  set (n := match d with 1 => _ | _ => _ end) in *.
  pose proof (push_spec v (length v) (n*N.of_nat j) (skipn h l1) bh1) as U.
  destruct (push _ _ _ _ _) as [l2 bh2]. injection H as <- <-. split; [exact W1|].
  unfold D in F, U. cbn [fst snd] in F, U. destruct p as [w wn k m].
  cbn [pnum pword] in *. assert (Hk : (n * N.of_nat d <= k)%N).
  { apply Bool.orb_false_elim in Z. destruct Z as [_ Z]. apply Nat.eqb_neq in Z.
    destruct d as [|[|[|d]]]; subst n; [lia|lia| |rewrite N.mul_comm; apply N.Div0.mul_div_le].
    rewrite N.div2_div, N.mul_comm. apply N.Div0.mul_div_le. }
  pose proof (eat_many (N.to_nat n) (skipn h l1 *> den bh1) (w^^(N.to_nat (k-n*N.of_nat d)) *> m *> den t) K) as Q.
  rewrite Nnat.N2Nat.inj_mul, Nnat.Nat2N.id in U.
  rewrite <-U, skip_first, F, <-!Str_app_assoc, <-lpow_add in Q.
  replace (N.to_nat n * d + N.to_nat (k-n*N.of_nat d)) with (N.to_nat k) in Q by lia.
  rewrite (Str_app_assoc _ m), (Str_app_assoc _ m) in Q.
  unfold at_. rewrite Hr. exact Q.
Qed.
Lemma load_spec g y bh p t ru se fa wa co du :
  Rules.cache_WF find_rule ru -> Segs.cache_WF (seg tR tL) se -> r y = [] -> g -->* at_ y bh (p::t) ->
  gets g (load y bh p t ru se fa wa co du).
Proof.
  intros H1 H2 Hr H. destruct p as [w n k m]. unfold load.
  unfold at_ in H. rewrite Hr in H. cbn [den] in H.
  destruct k as [|k]; (apply put_spec; [assumption..|]; unfold at_; cbn [l r s sgn den]); [exact H|].
  rewrite <-Str_app_assoc, <-lpow_N_succ, N.succ_pred by discriminate. exact H.
Qed.
Lemma eat_spec g y bh p t ru se fa wa co du :
  Rules.cache_WF find_rule ru -> Segs.cache_WF (seg tR tL) se -> r y = [] -> g -->* at_ y bh (p::t) ->
  gets g (eat y bh p t ru se fa wa co du).
Proof.
  intros H1 H2 Hr H. unfold eat.
  destruct (N.ltb _ _); [now apply load_spec|].
  destruct (try_rule 12 y bh p t ru) as [o ru1] eqn:E. apply try_rule_spec in E; [|assumption..].
  destruct E as [W1 E]. destruct o as [[[x bh1] ah1]|].
  { apply put_spec; [assumption..|]. eapply evstep_trans; [exact H|exact E]. }
  destruct (N.leb _ _); [now apply load_spec|]. destruct (Nat.ltb _ _); [now apply load_spec|]. clear E.
  destruct (try_rule 100 y bh p t ru1) as [o ru2] eqn:E. apply try_rule_spec in E; [|assumption..].
  destruct E as [W2 E]. destruct o as [[[x bh1] ah1]|].
  { apply put_spec; [assumption..|]. eapply evstep_trans; [exact H|exact E]. }
  clear E. destruct (try_rule 500 y bh p t ru2) as [o ru3] eqn:E. apply try_rule_spec in E; [|assumption..].
  destruct E as [W3 E]. destruct o as [[[x bh1] ah1]|]; [|now apply load_spec].
  apply put_spec; [assumption..|]. eapply evstep_trans; [exact H|exact E].
Qed.

Lemma E_runs a : ~ halts tm (cf E R a (const S0)).
Proof.
  apply progress_nonhalt with (P := fun c => exists a, c = cf E R a (const S0)); [|now exists a].
  intros c [b ->]. exists (cf E R ([S1] *> b) (const S0)). split; [now eexists|].
  cbn. rewrite (const_unfold _ S0) at 1. apply progress_base. econstructor. reflexivity.
Qed.
Lemma move_spec z : good z ->
  match move tR tL z with Some z' => gets (conf z) z' | None => ~ halts tm (conf z) end.
Proof.
  destruct z as [x pl pr ru se fa wa co du]. intros [W1 W2]. cbn [rules segs] in W1, W2. unfold move.
  destruct (run x) as [l0 r0 s0 sg] eqn:E. pose proof (run_to (den pl) (den pr) E) as H.
  change (to_config x (den pl) (den pr)) with (conf (St x pl pr ru se fa wa co du)) in H.
  set (g := conf _) in *. destruct r0 as [|c r0]; [|split; [now split|exact H]].
  assert (H1 : let '(ah,bh) := match sg with R => (pr,pl) | L => (pl,pr) end in
    g -->* cf s0 sg (l0 *> den bh) (den ah)) by (destruct sg; exact H). clear H.
  destruct (match sg with R => _ | L => _ end) as [ah bh].
  pose proof (absorb_spec (S (length l0)) (length l0) l0 bh) as A. cbv zeta.
  destruct (absorb _ _ l0 bh) as [l1 bh1]. unfold D in A. cbn [fst snd] in A.
  pose proof (eq_ind _ (fun a => g -->* cf s0 sg a (den ah)) H1 _ (eq_sym A)) as H2.
  clear H1 A. rename H2 into H1.
  destruct ah as [|p t].
  - assert (B : forall l2 bh2, l2 *> den bh2 = l1 *> den bh1 ->
      g -->* at_ (Build_T l2 [S0] s0 sg) bh2 []).
    { intros l2 bh2 B. unfold at_. cbn [l r s sgn den]. rewrite B. cbn. rewrite <-const_unfold. exact H1. }
    pose proof (repack_spec 6 l1 bh1) as P. destruct (repack 6 l1 bh1) as [l2 bh2]. unfold D in P.
    destruct sg.
    + destruct s0, co; (apply put_spec; [assumption..|]; now apply B).
    + destruct s0; try (destruct co; (apply put_spec; [assumption..|]; now apply B)).
      intros N. apply (E_runs (l1 *> den bh1)). exact (proj1 (halts_evstep_iff _ _ _ H1) N).
  - assert (O : forall fa wa co du, gets g (eat (Build_T l1 [] s0 sg) bh1 p t ru se fa wa co du)).
    { intros. now apply eat_spec. }
    destruct du; [|apply O]. destruct sg; [apply O|]. destruct bh1 as [|[u un nb e] [|]]; try apply O.
    destruct p as [w n [|k] m]; [|apply O]. cbn [pnum plits].
    destruct (as_block u nb e) as [[h nb1]|] eqn:K; [|apply O]. apply as_block_spec in K.
    destruct (through _ _ _ _ _ _ _ _) as [o se1] eqn:F. apply through_spec in F; [|exact W2].
    destruct F as [W3 F]. destruct o as [[[x1 pl1] pr1]|].
    + split; [now split|]. eapply evstep_trans; [exact H1|].
      cbn [den N.to_nat lpow] in *. rewrite K, <-Str_app_assoc. exact F.
    + apply put_spec; [assumption..|]. exact H1.
Qed.
Lemma many_spec n : forall z, good z ->
  match many tR tL n z with Some z' => gets (conf z) z' | None => ~ halts tm (conf z) end.
Proof.
  induction n as [|n IH]; intros z W; cbn [many]; [now apply move_spec|].
  pose proof (IH z W) as H. destruct (many tR tL n z) as [z1|]; [|exact H]. destruct H as [W1 H].
  pose proof (IH z1 W1) as H1. destruct (many tR tL n z1) as [z2|].
  - destruct H1 as [W2 H1]. split; [exact W2|]. eapply evstep_trans; eassumption.
  - intros N. apply H1. exact (proj1 (halts_evstep_iff _ _ _ H) N).
Qed.
End tables.

Lemma follow n : many (mk R) (mk L) n init = None -> ~ halts tm c0.
Proof.
  intros H. pose proof (many_spec _ _ (fun q => mk_spec q R) (fun q => mk_spec q L) n init) as G. rewrite H in G.
  change c0 with (conf init).
  apply G. split; [apply Rules.hmap_make_cache_WF|apply Segs.hmap_make_cache_WF].
Qed.
Lemma reached : many (mk R) (mk L) 25 init = None.
Proof. native_check_eq. Qed.

Theorem nonhalt : ~ halts tm c0.
Proof. exact (follow 25 reached). Qed.
Print Assumptions nonhalt.
