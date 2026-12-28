From BusyCoq Require Import RWLAcc62_BigUint.

Ltac solve_nonhalt' bsz bmaxT mnc T :=
  eapply (decide_nonhalt_spec _ bsz bmaxT true (of_nat (N.to_nat mnc)) T);
  native_cast_no_check (eq_refl true). 

Ltac solve_nonhalt bsz := solve_nonhalt' bsz 3200 0%N (10^8)%N.






























Lemma nonhalt46: ~halts (TM_from_str "1RB0RA_0LC0RA_0LE1LD_1LC0LF_1LA0LD_0LA---") c0.
Proof. solve_nonhalt' 203 100000 2%N (10^8)%N. Time Qed.
