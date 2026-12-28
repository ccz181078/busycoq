From BusyCoq Require Import Individual62 Helper ES_v3.
From Coq Require Import Bool List Zpow_facts FSets.FMapPositive String ZArith NArith Lia.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.

From BusyCoq Require Import Sk1Class1_M5_Binary_Base.
Local Open Scope Z_scope.

Import M5Clock M5Checks.
Local Opaque M5Entry.boundaries M5Frozen.check.

Lemma entry99 : M5Frozen.check true 0 (Z.to_nat 178081)=true. Proof. native_check_eq. Qed.

Module TM99.
Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.direct true m97 _ bounds1 entry99). Qed.
End TM99.

