From BusyCoq Require Import Individual62.
Require Import String.

(* Long45 and mirrored Long63.  The stack frames are complementary
   (0 followed by n+1 ones, resp. 1 followed by n+1 zeros).
   The right side is shared, with no restriction on its contents. *)
Module TM108.
Definition tm := Eval compute in (TM_from_str "1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---").
Definition tm' := Eval compute in (TM_from_str "1LB0RE_0RC0LA_1RE0LD_0LB---_0RF0RD_1RA0RF").
Definition machine (b:bool) := if b then tm' else tm.

Fixpoint left (b:bool) l :=
  match l with
  | [] => 0inf << 1 << (if b then 0 else 1)
  | n::l => if b then left b l << 1 <* [0]^^(1+n)
            else left b l << 0 <* [1]^^(1+n)
  end.

Inductive Config :=
| call (l:list nat) (r:side)
| scan (n:nat) (l:list nat) (r:side)
| test (n:nat) (l:list nat) (r:side)
| ret (l:list nat) (r:side).

Definition decode (b:bool) c := match c with
| call l r => if b then left b l << 1 {{A}}> r
              else left b l << 0 << 1 {{B}}> r
| scan n l r => if b then left b (n::l) {{F}}> r
                else left b (n::l) << 0 {{A}}> r
| test n l r => if b then left b (n::l) {{D}}> r
                else left b (n::l) << 0 {{F}}> r
| ret l r => if b then left b l <{{A}} 0>>r
             else left b l <{{E}} 0>>0>>r
end.

Definition f c := match c with
| call l (0>>r) => Some (ret l (1>>r))
| call l (1>>0>>r) => Some (scan 1 l r)
| call l (1>>1>>r) => Some (test 1 l r)
| scan n l (0>>r) => Some (call (n::l) r)
| scan n l (1>>r) => Some (scan (S n) l r)
| test n l (0>>0>>r) => Some (scan 0 (n::l) r)
| test n l (0>>1>>r) => Some (test 0 (n::l) r)
| test _ _ (1>>_) => None
| ret [] r => Some (call [] (1>>0>>r))
| ret (O::l) r => Some (ret l (1>>0>>r))
| ret (S O::l) r => Some (ret l (0>>0>>0>>r))
| ret (S (S n)::l) r => Some (call (O::n::l) r)
end.

Lemma f_spec b c: match f c with
| Some c' => decode b c -[machine b]->+ decode b c'
| None => halts (machine b) (decode b c)
end.
Proof.
  destruct c as [l [[] r]|n l [[] r]|n l [[] r]|[|[|[|n]] l] r].
  2,5: destruct r as [[] r].
  all: destruct b; cbn [f decode left]; esx.
Qed.

Lemma eqv_model b: halts (machine b) c0 <-> iter_halts f (call [] 0inf).
Proof.
  erewrite <-(halts_iff _ _ _ f (decode b) (fun _=>True)); trivial.
  - apply halts_evstep_iff; destruct b; cbn [decode left]; esx.
  - intros c _; specialize (f_spec b c); destruct (f c); tauto.
Qed.
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof. rewrite (eqv_model false), (eqv_model true); tauto. Qed.
End TM108.
