From BusyCoq Require Import Individual62 Helper PR82Shared.
From Coq Require Import String.

Definition tm := Eval compute in (TM_from_str "1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---").
Local Lemma run_ok : Common.is_none (Common.run_pow false 22 Common.initFast) = true.
Proof. native_check_eq. Qed.
Theorem halt : halts tm c0.
Proof. exact (Common.halt_from_check false run_ok). Qed.
