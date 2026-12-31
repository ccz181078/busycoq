Require Import ZArith Uint63 PrimString.
From BusyCoq Require Import BigUint.
From Big Require Import ReturnBig.
Import TM436Big.
Open Scope uint63.

(* Words written by enc.py: six bits a character, the last token first; a token is
   its kind (0, 1, X, D), the number of limbs, and the limbs, highest first. Not trusted. *)
Definition six s i := PrimString.get s i - 48.
Definition limb s p :=
  six s p lor (six s (p+1) << 6) lor (six s (p+2) << 12) lor (six s (p+3) << 18) lor (six s (p+4) << 24)
  lor (six s (p+5) << 30) lor (six s (p+6) << 36) lor (six s (p+7) << 42) lor (six s (p+8) << 48).
Definition limbs s p k :=
  match to_Z k with
  | Zpos q => snd (Pos.iter (fun '(i,a) => (i+9, BigUintCons (limb s i) a)) (p,BigUintNil) q)
  | _ => BigUintNil
  end.
Definition token s '(p,w) :=
  let k := six s (p+1) lor (six s (p+2) << 6) lor (six s (p+3) << 12) in
  let n := limbs s (p+5) k in
  let c := six s p in
  (p+5+9*k, if c =? 0 then b0 w else if c =? 1 then b1 w else if c =? 2 then bX n w else bD n w).
Definition dec s (n:positive) w := snd (Pos.iter (token s) (0,w) n).
