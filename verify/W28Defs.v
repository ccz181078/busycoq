From BusyCoq Require Import Individual62.
From Coq Require Import ZArith List Bool String.
Import ListNotations.
Close Scope sym_scope.

Definition W28 := Eval compute in (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---").
Definition W28_2 := Eval compute in (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---").
Definition W28_3 := Eval compute in (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LB---").

Local Open Scope Z_scope.
Local Open Scope list_scope.

Inductive mark : Type := mark_blank | mark_S | mark_H.

Record reading_start : Type := Start {
  st_M : Z;
  st_A : Z;
  st_h : mark;
  st_p : Z;
  st_aux : bool
}.

Inductive qdigit : Type := qd1 | qd2 | qd3.

Definition segment : Type := (Z * qdigit)%type.

Fixpoint parse_pos (n : positive) (z : Z) : option (list segment * Z) :=
  match n with
  | xO (xO m) => parse_pos m (z + 2)
  | xI (xO m) =>
    match parse_pos m 0 with
    | Some (l, u) => Some ((z + 2, qd1) :: l, u)
    | None => None
    end
  | xO (xI m) => Some ([(z + 2, qd2)], Zpos m)
  | xI (xI m) => Some ([(z + 2, qd3)], Zpos m)
  | xO xH => Some ([(z + 2, qd2)], 0)
  | xI xH => Some ([(z + 2, qd3)], 0)
  | xH => None
  end.

Definition parse (a : Z) : option (list segment * Z) :=
  match a with
  | Zpos n => parse_pos n 0
  | _ => None
  end.

Fixpoint seg_len (l : list segment) : Z :=
  match l with
  | [] => 0
  | (d, _) :: t => d + seg_len t
  end.

Definition seg_k (s : segment) : Z :=
  fst s - 1 + match snd s with qd2 => 1 | _ => 0 end.

Fixpoint seg_sum (c : Z) (l : list segment) : Z :=
  match l with
  | [] => 0
  | s :: t => 2 ^ (3 * seg_len l / 2) * (2 ^ (seg_k s + 2) - c) + seg_sum 1 t
  end.

Definition seg_eta (l : list segment) : Z :=
  match snd (List.last l (0, qd1)) with
  | qd2 => 1
  | qd3 => 4
  | qd1 => 0
  end.

Definition read_D (M : Z) (l : list segment) : Z := M + 3 * seg_len l / 2 + 1.

Definition read_e (l : list segment) : Z := seg_eta l + seg_sum 3 l.

Definition carry_j (k : Z) : Z := (3 * k + 1) / 2.

Definition carry_d (k d : Z) : Z := d + carry_j k + 1.

Definition carry_v (k v : Z) : Z := (2 * v - 1) * 2 ^ carry_j k + 1.

Definition add_v (first : bool) (k v : Z) : Z :=
  if first then 2 ^ (k + 1) - 1 else v + 2 * (2 ^ k - 1).

Fixpoint read_fits (first : bool) (d v : Z) (l : list segment) : bool :=
  match l with
  | [] => v <=? 2 ^ d
  | s :: t =>
    let k := seg_k s in
    let w := add_v first k v in
    let d' := carry_d k d in
    let v' := carry_v k w in
    (w <=? 2 ^ d) && (v' + 2 <? 2 ^ d') &&
    match snd s with
    | qd1 => read_fits false d' (v' + 1) t
    | qd2 => read_fits false d' v' t
    | qd3 => read_fits false (d' + 1) (2 * v' + 2) t
    end
  end.

Record read_result : Type := ReadResult {
  res_q : Z;
  res_u : Z;
  res_D : Z;
  res_e : Z
}.

Definition read (z : reading_start) : option read_result :=
  match parse (st_A z) with
  | Some (l, u) =>
    let q := seg_len l in
    if read_fits true (st_M z) 0 l && (q <? st_p z) && (0 <? u) && (u <? 2 ^ (st_p z - q))
    then Some (ReadResult q u (read_D (st_M z) l) (read_e l))
    else None
  | None => None
  end.

Definition ret_J (a : Z) : Z := a / 2.

Definition ret_beta (a : Z) : Z := a mod 2.

Definition ret_n (d a : Z) : Z := d + ret_J a + 1.

Definition ret_t (v a : Z) : Z := (2 * v - 1) * 2 ^ ret_J a + 2 - ret_beta a.

Definition ret_start (d v a : Z) : reading_start :=
  let M' := ret_n d a + ret_beta a in
  Start M'
    (2 ^ (ret_J a - 1) * (2 ^ (d + 1) - 2 * v + 1))
    (if ret_beta a =? 1 then mark_S else mark_blank)
    (M' - 1)
    false.

Definition ret (d v a : Z) : option reading_start :=
  if (0 <? v) && (v <=? 2 ^ d) && (1 <=? ret_J a) && (ret_t v a <=? 2 ^ ret_n d a) &&
     (0 <? st_A (ret_start d v a)) && (st_A (ret_start d v a) <? 2 ^ (ret_n d a - 1))
  then Some (ret_start d v a)
  else None.

Definition start_in_range (z : reading_start) : bool :=
  (0 <? st_A z) && (st_A z <? 2 ^ st_p z).

Definition start_ok (z : reading_start) : bool :=
  start_in_range z &&
  ((st_p z =? st_M z - 2) || (st_p z =? st_M z - 1)) &&
  (if st_aux z
   then match st_h z with mark_blank => false | _ => true end
   else (st_p z =? st_M z - 1) && match st_h z with mark_H => false | _ => true end).

Definition blank_Y (D u e : Z) : Z := 2 ^ (D - 1) + u - (e + 1) / 2.

Definition next_raw (z : reading_start) (o : read_result) : option reading_start :=
  let q := res_q o in
  let u := res_u o in
  let D := res_D o in
  let e := res_e o in
  let l := st_p z - q in
  match st_h z with
  | mark_S => ret D (e + 2 * (3 * 2 ^ l - u - 1)) (3 * (l + 1) + 1)
  | mark_H =>
    if 2 ^ (l - 1) <? u
    then ret D (e + 2 * (2 ^ l - u - 1)) (3 * l)
    else None
  | mark_blank =>
    let Y := blank_Y D u e in
    let f := Z.log2 Y in
    if (0 <? Y) && (u <? 2 ^ f) && ((f =? D - 2) || (f =? D - 1))
    then
      if Z.even e then Some (Start D (Y + 1 - 2 ^ f) mark_S f true)
      else if f =? D - 1 then Some (Start (D + 1) (Y + 1) mark_H D true)
      else ret (D + 1) (2 * (2 ^ D - Y - 1)) (3 * (D - 1) + 1)
    else None
  end.

Definition next (z : reading_start) : option reading_start :=
  if start_ok z then
    match read z with
    | Some o =>
      match next_raw z o with
      | Some z' => if start_in_range z' then Some z' else None
      | None => None
      end
    | None => None
    end
  else None.

Definition first_start : reading_start := Start 6 6 mark_S 5 false.

Definition reading_from_first (n : nat) : option reading_start :=
  Nat.iter n
    (fun o => match o with Some z => next z | None => None end)
    (Some first_start).

Definition origin : nat := 80%nat.

Definition reading (i : nat) : option reading_start := reading_from_first (origin + i)%nat.

Fixpoint nu2_pos (n : positive) : Z :=
  match n with
  | xO m => 1 + nu2_pos m
  | _ => 0
  end.

Definition nu2 (a : Z) : Z :=
  match a with
  | Zpos n => nu2_pos n
  | _ => 0
  end.

Definition st_K (z : reading_start) : Z := 1 + nu2 (st_A z).

Definition st_L (z : reading_start) : Z := st_M z - st_K z.

Definition st_x (z : reading_start) : Z :=
  if st_aux z then st_A z else st_A z / 2 ^ (st_K z - 1).

Definition st_q (z : reading_start) : option Z :=
  option_map (fun o => seg_len (fst o)) (parse (st_A z)).

Definition st_r (z : reading_start) : option Z :=
  option_map (fun q => if st_aux z then q else q - st_K z + 1) (st_q z).

Definition st_j (z' : reading_start) : Z := if st_aux z' then 0 else 2.

Fixpoint pos_C (i : nat) : option Z :=
  match i with
  | O => Some 0
  | S i' =>
    match pos_C i', reading i', reading (S i') with
    | Some c, Some z, Some z' => option_map (fun r => c + r - st_j z') (st_r z)
    | _, _, _ => None
    end
  end.

Definition pos_b (i : nat) : option Z :=
  match pos_C i, reading i with
  | Some c, Some z => option_map (Z.add c) (st_r z)
  | _, _ => None
  end.

Definition pos_j (i : nat) : option Z := option_map st_j (reading (S i)).

Definition pos_C' (i : nat) : option Z := pos_C (S i).

Fixpoint ones_pos (n : positive) : Z :=
  match n with
  | xH => 1
  | xO m => ones_pos m
  | xI m => 1 + ones_pos m
  end.

Definition ones (a : Z) : Z :=
  match a with
  | Zpos n => ones_pos n
  | _ => 0
  end.

Definition pi_t (t W : Z) : Z := if t <=? 0 then 0 else ones (W mod 2 ^ t).
