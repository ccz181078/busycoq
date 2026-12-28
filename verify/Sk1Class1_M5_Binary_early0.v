From BusyCoq Require Import Individual62 Helper ES_v3.
From Coq Require Import Bool List Zpow_facts FSets.FMapPositive String ZArith NArith Lia.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.

From BusyCoq Require Import Sk1Class1_M5_Binary_Base.
Local Open Scope Z_scope.

Import M5Clock M5Checks.
Local Opaque M5Entry.boundaries M5Frozen.check.

Lemma early0 : M5Frozen.check false 0 (Z.to_nat 100000)=true. Proof. native_check_eq. Qed.

Module TM97.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m97 _ bounds0 early0). Qed.
End TM97.

Module TM100.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct false m100 _ bounds0 early0). Qed.
End TM100.

