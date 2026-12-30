From BusyCoq Require Import Individual62 S2Core S2Cast BB6Increment.
From BusyCoq Require Bellv1 Bellv2 CubicMess_v3 Eqv_v2.
From BusyCoq.M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC Require Halt.

Lemma increment_decided : IncrementDecided.
Proof.
  constructor; [exact (pos Bellv1.TM1.halt)|].
  constructor; [exact (pass Eqv_v2.TM532.eqv (pos Bellv2.halt))|].
  constructor; [exact (pos CubicMess_v3.TM4b.halt)|].
  constructor; [exact (pos Halt.halt)|constructor].
Qed.
