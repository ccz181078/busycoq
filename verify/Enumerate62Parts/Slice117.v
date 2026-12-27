From BusyCoq Require Import Helper.
Require Import Enumerate62Data.

Lemma checked : TNF62Data.certified 117.
Proof. apply TNF62Data.by_computation. native_check_eq. Qed.
