From BusyCoq Require Import Individual62 Helper ES_v3.
From Coq Require Import Bool List Zpow_facts FSets.FMapPositive String ZArith NArith Lia.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.

From BusyCoq Require Import Sk1Class1_M5_Binary_Base.
Local Open Scope Z_scope.

Import M5Clock M5Checks.
Local Opaque M5Entry.boundaries M5Frozen.check.

Lemma entry98 : M5Frozen.check true (-1) (Z.to_nat 230220)=true. Proof. native_check_eq. Qed.

Module TM98.
Definition tm := Eval compute in (TM_from_str "1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC").
Theorem nonhalt: ~halts tm c0.
Proof. exact (M5Finish.mirrored _ bounds1 entry98). Qed.
End TM98.

