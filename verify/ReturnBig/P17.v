From BusyCoq Require Import Individual62 Return436. From Big Require Import ReturnBig End S16. Import TM436 TM436Big.
Theorem p : halts tm (enter blank (T (S16 tt))).
Proof. apply (ends_ok 12). native_cast_no_check (@eq_refl bool true). Time Qed.
