From BusyCoq Require Import Individual62 Helper ES_v3.
From Coq Require Import Bool List Zpow_facts FSets.FMapPositive String ZArith NArith Lia.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.

From BusyCoq Require Import Sk1Class1_M5_Binary_Base.
Local Open Scope Z_scope.

Import M5Clock M5Checks.
Local Opaque M5Entry.boundaries M5Frozen.check.

Lemma late0 : M5Frozen.check false (-1) (Z.to_nat 100000)=true. Proof. native_check_eq. Qed.

Module TM96.
Definition tm := Eval compute in (TM_from_str "1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m96 _ bounds0 late0). Qed.
End TM96.

Module TM101.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m101 _ bounds0 late0). Qed.
End TM101.

