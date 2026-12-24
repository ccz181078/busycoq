(* Segments 200 to 224 of the orbit: visits 40*10^12 to 45*10^12. *)
From BusyCoq.M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC Require Import Orbit.
Lemma ok : slice 8 = true.
Proof. native_cast_no_check (eq_refl true). Qed.
